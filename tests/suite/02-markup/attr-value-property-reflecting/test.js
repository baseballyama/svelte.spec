import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.value-property'],
	description: 'For input types whose value property reflects the content attribute, assigning the property sets the attribute (for a text input it does not)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	async test({ target, assert, flushSync }) {
		// the removal of the server-rendered attribute may be deferred
		await new Promise((resolve) => setTimeout(resolve, 0));
		const inputs = [...target.querySelectorAll('input')];
		const attributes = () => inputs.map((input) => input.getAttribute('value'));
		assert.deepEqual(attributes(), ['a', 'a', 'a', 'a', null]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(attributes(), ['b', 'b', 'b', 'b', null]);
		assert.deepEqual(inputs.map((input) => input.value), ['b', 'b', 'b', 'b', 'b']);
	}
});
