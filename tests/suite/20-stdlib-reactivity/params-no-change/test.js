import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.reactivity.params.no-change"],
	description: "set to the same single value and delete of an absent pair re-run nothing",
	kind: "runtime",

	test({ module: m, assert, flushSync }) {
		const params = new m.SvelteURLSearchParams('a=1&b=2');
		const log = [];
		const stop = m.watch(log, () => params.toString());
		flushSync();
		params.set('a', '1');
		params.delete('x');
		params.delete('b', '3');
		flushSync();
		assert.deepEqual(log, ['a=1&b=2']);
		params.delete('b', '2');
		flushSync();
		assert.deepEqual(log, ['a=1&b=2', 'a=1']);
		stop();
	}
});
