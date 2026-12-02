import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.reflect.json', 'ce.reflect.remove', 'ce.reflect.initial'],
	description: 'Reflected Array and Object props: a fallback is written as JSON, a null fallback writes no attribute, null removes the attribute and nested or unicode values are written as JSON.stringify gives them (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync }) {
		const el = document.createElement('ce-t-reflect-json-remove');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.getAttribute('list'), '[1]');
		assert.equal(el.hasAttribute('obj'), false);
		el.obj = { a: [{ b: 'é"' }] };
		flushSync();
		assert.equal(el.getAttribute('obj'), '{"a":[{"b":"é\\""}]}');
		el.list = null;
		flushSync();
		assert.equal(el.hasAttribute('list'), false);
		el.list = [];
		flushSync();
		assert.equal(el.getAttribute('list'), '[]');
		el.remove();
	}
});
