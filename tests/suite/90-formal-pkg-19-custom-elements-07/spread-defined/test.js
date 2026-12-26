import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.spread"],
	description: "A spread attribute on a custom element follows the model (generated from the Lean model, scenario spread-defined; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the values that the setters received, and the attributes
		const expected = [
			[[],{}],
			[["foo=s:a"],{"bar":"a"}],
			[["foo=o:1"],{"bar":"[object Object]"}],
			[[],{"bar":"[object Object]"}],
			[["foo=f:1"],{"bar":"[object Object]"}],
			[["foo=f:2"],{"bar":"[object Object]"}],
			[["foo=n"],{}],
			[["foo=i:5"],{"bar":"5"}],
			[["foo=u"],{}],
			[["foo=b:false"],{"bar":"false"}],
			[["foo=n"],{}],
			[["foo=a:1:1,2"],{"bar":"1,2"}]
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
