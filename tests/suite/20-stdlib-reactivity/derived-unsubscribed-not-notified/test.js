import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const a = m.writable(1);
	const b = m.derived(a, (n) => n * 2);
	const values = [];
	const u1 = b.subscribe((v) => values.push(v));
	a.set(2);
	u1();
	a.set(3);
	assert.deepEqual(values, [2, 4]);

	const x = m.writable(2);
	const y = m.writable(3);
	const z = m.derived([x, y], ([x, y]) => x * y);
	const products = [];
	const u2 = z.subscribe((v) => products.push(v));
	x.set(4);
	y.set(5);
	u2();
	x.set(6);
	assert.deepEqual(products, [6, 12, 20]);

	const s = m.writable('one');
	const n = m.writable(1);
	const c = m.derived([s, n], ([s, n]) => `${s} ${n}`);
	assert.equal(m.get(c), 'one 1');
	s.set('two');
	n.set(2);
	assert.equal(m.get(c), 'two 2');
}

export default defineTest({
	spec: ['lib.store.derived.single', 'lib.store.derived.array', 'lib.store.derived.lazy'],
	description: 'Derived stores of one store and of several stores deliver the mapped values while subscribed and nothing after the last unsubscribe; get computes the current value on demand (ported from tests/store "maps a single store", "maps multiple stores" and "allows derived with different types")',
	kind: 'runtime',

	test: run,
	testServer: run
});
