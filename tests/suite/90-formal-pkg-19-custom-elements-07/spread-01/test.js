import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.spread"],
	description: "A spread attribute on a custom element follows the model (generated from the Lean model, scenario spread-01; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the values that the setters received, and the attributes
		const expected = [
			[["foo=n"],{"baz":"[object Object]"}],
			[["foo=a:1:1,2","bar=a:1:1,2"],{}],
			[["bar=n"],{"baz":"[object Object]","data-y":"1,2"}],
			[["foo=o:1","bar=f:1"],{"baz":"false","data-y":"7"}],
			[["foo=o:2","bar=i:7"],{}],
			[["foo=n","bar=b:false"],{"data-y":"[object Object]"}],
			[["foo=s:a","bar=n"],{"data-y":"[object Object]"}]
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
