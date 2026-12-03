import { defineTest } from '#harness';

// svelte/store behaves the same in the client and the server variant, so both run the same checks
function run({ module: m, assert }) {
	let setter;
	let updater;
	const r = m.readable(1, (set, update) => {
		setter = set;
		updater = update;
		return () => log.push('stop');
	});
	assert.deepEqual(Object.keys(r), ['subscribe']);
	const log = [];
	const u = r.subscribe((v) => log.push(v));
	setter(2);
	updater((v) => v + 1);
	u();
	assert.deepEqual(log, [1, 2, 3, 'stop']);
	const n = m.readable();
	assert.equal(m.get(n), undefined);
}

export default defineTest({
	spec: ["lib.store.readable"],
	description: "readable returns an object whose only property is subscribe; start receives set and update",
	kind: "runtime",

	test: run,
	testServer: run
});
