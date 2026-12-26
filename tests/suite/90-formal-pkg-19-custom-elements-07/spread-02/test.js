import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.data.spread"],
	description: "A spread attribute on a custom element follows the model (generated from the Lean model, scenario spread-02; client only: a server has no registry of custom elements)",
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, instance, logs }) {
		// after the mount and after each step: the values that the setters received, and the attributes
		const expected = [
			[[],{"bar":"b","baz":"1,2","data-y":"true","foo":"1,2"}],
			[[],{"baz":"","foo":""}],
			[[],{"bar":"","foo":""}],
			[["foo=i:7","baz=o:1","bar=n"],{"bar":"","data-y":"7","foo":""}],
			[["baz=o:2","foo=n"],{"bar":"","data-y":"7","foo":""}],
			[["foo=s:a","bar=s:","baz=n"],{"bar":"","foo":""}],
			[["foo=b:false","bar=s:a","baz=b:false"],{"bar":"","foo":""}]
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
