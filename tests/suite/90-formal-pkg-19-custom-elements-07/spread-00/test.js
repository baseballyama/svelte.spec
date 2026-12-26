import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.spread"],
	description: "A spread attribute on a custom element follows the model (generated from the Lean model, scenario spread-00; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the values that the setters received, and the attributes
		const expected = [
			[["foo=s:"],{"bar":"false"}],
			[["foo=n"],{"bar":"[object Object]","baz":"7","data-y":"7"}],
			[["foo=s:"],{"bar":"[object Object]","data-y":""}],
			[["foo=f:2"],{"bar":"0","baz":"b"}],
			[["foo=s:"],{"baz":"[object Object]","data-y":"1,2"}],
			[["foo=f:2"],{"bar":"1,2","baz":"true"}],
			[["foo=u"],{"bar":"1,2","baz":"[object Object]"}]
		];
		const el = target.firstElementChild;
		const state = () => [logs.splice(0), Object.fromEntries([...el.attributes].map((a) => [a.name, a.value]))];
		assert.deepEqual(state(), expected[0], 'after the mount');
		for (const [i, step] of instance.steps.entries()) {
			step();
			flushSync();
			assert.deepEqual(state(), expected[i + 1], 'after step ' + i);
		}
	}
});
