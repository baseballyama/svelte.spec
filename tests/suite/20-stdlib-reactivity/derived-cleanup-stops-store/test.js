import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const a = m.writable(0);
	const log = [];
	let off;
	const d = m.derived(a, (v, set) => {
		log.push(v);
		return () => {
			log.push(`cleanup ${v}`);
			const f = off;
			off = undefined;
			f?.();
		};
	});
	off = d.subscribe(() => {});
	a.set(1);
	// the second call of the cleanup function is that of the stop
	assert.deepEqual(log, [0, 'cleanup 0', 'cleanup 0', 1]);
	log.length = 0;
	a.set(2);
	assert.deepEqual(log, []);

	// the cleanup function returned by the last call is not called by a later period either
	d.subscribe(() => {})();
	assert.deepEqual(log, [2, 'cleanup 2']);
}

export default defineTest({
	spec: ['lib.store.derived.stopped', 'sec-derivedstart'],
	description:
		'When the cleanup function that a recomputation calls stops the derived store, that recomputation still calls the callback, whose cleanup function is then never called, and later writes do not',
	kind: 'runtime',

	test: run,
	testServer: run
});
