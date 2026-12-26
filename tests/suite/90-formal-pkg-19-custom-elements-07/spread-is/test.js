import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.spread","ce.data.is-attribute"],
	description: "A spread attribute on a custom element follows the model (generated from the Lean model, scenario spread-is; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the values that the setters received, and the attributes
		const expected = [
			[["foo=o:1"],{"bar":"[object Object]","is":"x-f1907spreadis-s"}],
			[["foo=f:1"],{"bar":"[object Object]","is":"x-f1907spreadis-s"}],
			[["foo=i:3"],{"bar":"3","is":"x-f1907spreadis-s"}],
			[["foo=o:2"],{"is":"x-f1907spreadis-s"}],
			[["foo=a:1:1,2"],{"bar":"1,2","is":"x-f1907spreadis-s"}]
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
