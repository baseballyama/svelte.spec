import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.map.set-nan"],
	description: "set(k, NaN) over NaN is a change because values are compared with IsStrictlyEqual",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['a', NaN]]);
		const log = [];
		const stop = m.watch(log, () => map.get('a'));
		flushSync();
		assert.equal(log.length, 1);
		map.set('a', NaN);
		flushSync();
		assert.equal(log.length, 2);
		stop();
	}
});
