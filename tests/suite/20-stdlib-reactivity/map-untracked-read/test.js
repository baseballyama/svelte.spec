import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.builtins.untracked"],
	description: "Reading a SvelteMap inside untrack returns the current value but records no dependency",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const map = new m.SvelteMap([['a', 1]]);
		assert.equal(map.get('a'), 1);
		const log = [];
		const stop = m.watch(log, () => m.untrack(() => `${map.get('a')} ${map.size} ${[...map]}`));
		flushSync();
		map.set('a', 2);
		map.set('b', 3);
		flushSync();
		assert.deepEqual(log, ['1 1 a,1']);
		stop();
	}
});
