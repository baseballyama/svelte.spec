import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.spread"],
	description: "A spread attribute on a custom element follows the model (generated from the Lean model, scenario spread-undefined; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the values that the setters received, and the attributes
		const expected = [
			[[],{"bar":"[object Object]","foo":"[object Object]"}],
			[[],{"bar":"a","foo":"a"}],
			[[],{"bar":"a","foo":"a"}],
			[[],{"bar":"b","foo":"b"}],
			[[],{}],
			[[],{}],
			[[],{"bar":"[object Object]","foo":"[object Object]"}],
			[[],{}],
			[[],{"bar":"true","foo":"true"}],
			[[],{}],
			[[],{"bar":"false","foo":"false"}]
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
