import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.spread"],
	description: "A spread attribute on a custom element follows the model (generated from the Lean model, scenario spread-04; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the values that the setters received, and the attributes
		const expected = [
			[["foo=s:b","baz=n"],{"bar":"false","data-y":"[object Object]"}],
			[["foo=s:","baz=s:"],{"bar":"false"}],
			[["foo=f:1","baz=b:false"],{}],
			[["baz=i:7","foo=n"],{"bar":"","data-y":"[object Object]"}],
			[["foo=f:2","baz=o:2"],{"bar":"[object Object]"}],
			[["baz=s:a","foo=n"],{"bar":"[object Object]","data-y":"a"}],
			[["foo=o:1","baz=i:0"],{"bar":"b","data-y":"7"}]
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
