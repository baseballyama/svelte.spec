import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.date","state.snapshot.tracking"],
	description: "A snapshot reads the time value of a SvelteDate, so a reaction that takes the snapshot depends on it. Effects only run on the client",
	kind: "runtime",
	modes: ["client","hydrate"],
	test({ target, assert, flushSync, logs }) {
		logs.length = 0;
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [1000]);
	}
});
