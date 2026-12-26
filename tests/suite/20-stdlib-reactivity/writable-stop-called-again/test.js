import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	// while the stop function runs
	let stops = 0;
	const a = m.writable(0, () => () => {
		if (++stops < 3) off_a();
	});
	const off_a = a.subscribe(() => {});
	off_a();
	assert.equal(stops, 3);
	off_a();
	assert.equal(stops, 3);

	// after it threw, until the store is started again
	stops = 0;
	const b = m.writable(0, () => () => {
		stops += 1;
		if (stops < 3) throw new Error('stop');
	});
	const off_b = b.subscribe(() => {});
	assert.throws(off_b, /stop/);
	assert.throws(off_b, /stop/);
	off_b();
	off_b();
	assert.equal(stops, 3);

	// when it is not callable
	const c = m.writable(0, () => 1);
	const off_c = c.subscribe(() => {});
	assert.throws(off_c, TypeError);
	assert.throws(off_c, TypeError);
}

export default defineTest({
	spec: ['sec-storesubscribe', 'lib.store.writable.unsubscribe-idempotent', 'lib.store.writable.stop', 'lib.store.writable.stop-result'],
	description:
		'A store without subscribers calls its stop function again for a repeated call of an unsubscriber while the stop function runs, after it threw, and if it is not callable, but not after it returned',
	kind: 'runtime',

	test: run,
	testServer: run
});
