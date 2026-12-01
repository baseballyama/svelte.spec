import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.builtins.shallow"],
	description: "Objects stored in a SvelteMap are not made reactive",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const value = { count: 0 };
		const map = new m.SvelteMap([['a', value]]);
		assert.equal(map.get('a'), value);
		const log = [];
		const stop = m.watch(log, () => map.get('a').count);
		flushSync();
		map.get('a').count = 1;
		flushSync();
		assert.deepEqual(log, [0]);
		stop();
	}
});
