import assert from 'node:assert/strict';

const sum = values => values.reduce((a, b) => a + b, 0);
const product = values => values.reduce((a, b) => a * b, 1);
const gcd = (a, b) => b === 0 ? a : gcd(b, a % b);
const tuples = axes => axes.reduce((rows, axis) => rows.flatMap(row => axis.map(h => [...row, h])), [[]]);

function add(histogram, period, count) {
  const updated = (histogram.get(period) ?? 0) + count;
  if (updated === 0) histogram.delete(period);
  else histogram.set(period, updated);
}

function multiply(a, x) {
  const result = new Map();
  for (const [j, countA] of a) {
    for (const [k, countX] of x) {
      const factor = gcd(j, k);
      add(result, (j / factor) * k, factor * countA * countX);
    }
  }
  return result;
}

const states = histogram => sum([...histogram].map(([length, count]) => length * count));
const key = histogram => JSON.stringify([...histogram].sort(([a], [b]) => a - b));

function intervalInstance({ axes, labels, guard, capacities, windows = {} }) {
  const sites = tuples(labels);
  assert.equal(sites.length, capacities.length);
  const faces = tuples(labels.map(axis => [1, ...axis])).map(face => {
    const period = product(face);
    const weights = sites.map(site => face.every((label, j) => label === 1 || label === site[j])
      ? product(site) / period : 0);
    const maximum = sum(weights.map((weight, j) => weight * capacities[j]));
    const [lower, upper] = windows[face.join(',')] ?? [0, maximum];
    const free = face.filter(h => h === 1).length;
    assert(0 <= lower && lower <= upper && upper <= maximum);
    if (free === 0) assert.deepEqual([lower, upper], [0, maximum]);
    return { period, weights, lower, upper, free };
  });
  const a = new Map([guard, ...axes].map(period => [period, 1]));

  function faceValue(face, numerators) {
    return sum(face.weights.map((weight, j) => weight * numerators[j]));
  }

  function feasible(numerators, denominator = 1) {
    return faces.every(face => {
      const value = faceValue(face, numerators);
      return face.lower * denominator <= value && value <= face.upper * denominator;
    });
  }

  // This returns denominator * Y(numerators / denominator).
  function scaledY(numerators, denominator = 1) {
    const result = new Map();
    for (const face of faces) {
      const span = (face.upper - face.lower) * denominator;
      const value = faceValue(face, numerators);
      const marked = face.free % 2 === 0 ? value - face.lower * denominator
        : face.upper * denominator - value;
      add(result, guard * face.period, marked);
      add(result, face.period, guard * (span - marked));
    }
    return result;
  }

  const b = multiply(a, scaledY(capacities.map(() => 0)));
  return { a, b, faces, sites, scaledY, feasible, guard, capacities };
}

// Search all quotient lengths up to the exact state count. Filters use only
// positivity and the product rule. No assumption on face or guard layers is used.
function exhaustiveQuotients(a, b) {
  if (states(b) % states(a) !== 0) return [];
  const limit = states(b) / states(a);
  const options = [];
  for (let period = limit; period >= 1; period--) {
    const column = multiply(a, new Map([[period, 1]]));
    if ([...column].every(([k, value]) => value <= (b.get(k) ?? 0))) options.push({ period, column });
  }
  const lastOption = new Map();
  options.forEach(({ column }, j) => { for (const k of column.keys()) lastOption.set(k, j); });
  const rowsEndingHere = options.map(() => []);
  for (const k of b.keys()) {
    if (!lastOption.has(k)) return [];
    rowsEndingHere[lastOption.get(k)].push(k);
  }
  const witnesses = [];
  const remaining = new Map(b);
  const witness = new Map();
  function visit(j, budget) {
    if (j === options.length) {
      if (budget === 0 && remaining.size === 0) witnesses.push(key(witness));
      return;
    }
    const { period, column } = options[j];
    let lower = 0;
    let upper = Math.min(Math.floor(budget / period),
      ...[...column].map(([k, cost]) => Math.floor((remaining.get(k) ?? 0) / cost)));
    for (const k of rowsEndingHere[j]) {
      const count = (remaining.get(k) ?? 0) / column.get(k);
      if (!Number.isInteger(count)) return;
      lower = Math.max(lower, count);
      upper = Math.min(upper, count);
    }
    for (let count = lower; count <= upper; count++) {
      if (count) witness.set(period, count);
      for (const [k, cost] of column) add(remaining, k, -count * cost);
      visit(j + 1, budget - count * period);
      for (const [k, cost] of column) add(remaining, k, count * cost);
    }
    witness.delete(period);
  }
  visit(0, limit);
  return witnesses.sort();
}

const trials = [
  { name: 'one axis, one composite label equal to its axis', axes: [4], labels: [[4]],
    guard: 9, capacities: [1], point: [0] },
  { name: 'nested and overlapping composite labels', axes: [12], labels: [[4, 6, 12]],
    guard: 25, capacities: [1, 1, 1], windows: { 1: [5, 18] }, point: [0, 1, 0] },
  { name: 'two whole-axis labels with colliding projection lengths', axes: [4, 9], labels: [[4], [9]],
    guard: 25, capacities: [1], point: [0] },
  { name: 'two axes with zero-capacity positions', axes: [4, 9], labels: [[2, 4], [3, 9]],
    guard: 25, capacities: [1, 0, 0, 1], windows: { '1,1': [3, 20] }, point: [1, 0, 0, 0] },
  { name: 'rational feasibility with no integral array', axes: [4], labels: [[2]],
    guard: 9, capacities: [1], windows: { 1: [1, 1] }, point: [1], denominator: 2 },
];

for (const trial of trials) {
  const instance = intervalInstance(trial);
  const { a, b, faces, sites, feasible, scaledY, guard, capacities } = instance;
  const denominator = trial.denominator ?? 1;
  assert(feasible(trial.point, denominator));
  assert([...b.values()].every(count => count > 0));
  const signedSample = scaledY(trial.point, denominator);
  assert([...signedSample.values()].every(count => count > 0));
  assert.equal(key(multiply(a, signedSample)), key(new Map([...b].map(([k, c]) => [k, c * denominator]))));
  const expectedSize = states(a) * guard * sum(faces.map(e => e.period * (e.upper - e.lower)));
  assert.equal(states(b), expectedSize);
  assert(states(b) <= states(a) * guard * 2 ** trial.axes.length *
    sum(sites.map((v, j) => product(v) * capacities[j])));
  const arrays = tuples(capacities.map(capacity => Array.from({ length: capacity + 1 }, (_, x) => x))).filter(x => feasible(x));
  const expected = arrays.map(x => {
    const y = scaledY(x);
    assert.deepEqual(sites.map(v => y.get(guard * product(v)) ?? 0), x);
    return key(y);
  }).sort();
  assert.equal(new Set(expected).size, arrays.length);
  const actual = exhaustiveQuotients(a, b);
  assert.deepEqual(actual, expected);
  console.log(`PASS ${trial.name} | ${actual.length} quotient classes | ${states(b)} target states`);
}

// With no axes, a composite guard alone cannot exclude proper guard divisors.
const boundary = intervalInstance({ axes: [], labels: [], guard: 4, capacities: [1] });
assert.equal(exhaustiveQuotients(boundary.a, boundary.b).length, 4);
assert.equal(new Set([key(boundary.scaledY([0])), key(boundary.scaledY([1]))]).size, 2);
console.log('PASS excluded boundary D = 0 | 4 quotient classes, 2 integral arrays');
