import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	const log = [];
	const a = m.writable(1, () => {
		log.push('a start');
		return () => log.push('a stop');
	});
	const d = m.derived(a, (v, set) => {
		log.push(`fn ${v}`);
		set(v);
		return () => log.push(`cleanup ${v}`);
	});
	log.push('created');
	const u = d.subscribe((v) => log.push(`run ${v}`));
	a.set(2);
	u();
	assert.deepEqual(log, ['created', 'a start', 'fn 1', 'run 1', 'cleanup 1', 'fn 2', 'run 2', 'a stop', 'cleanup 2']);
}

export default defineTest({
	spec: ["lib.store.derived.cleanup","lib.store.derived.lazy"],
	description: "Dependencies are subscribed only while the derived store has subscribers; a function returned by the callback runs before the next call and on stop",
	kind: "runtime",

	test: run,
	testServer: run
});
