import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.params.set-collapse"],
	description: "set notifies when the values of a name change even if their concatenation is unchanged",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const params = new m.SvelteURLSearchParams('a=ab&a=c');
		const log = [];
		const stop = m.watch(log, () => params.getAll('a').length);
		flushSync();
		params.set('a', 'abc');
		flushSync();
		assert.deepEqual(log, [2, 1]);
		stop();
	}
});
