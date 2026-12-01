import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.hydration-remove-defaults', 'attr.runtime.value-property', 'attr.runtime.checked-property'],
	description: 'Dynamic value and checked set no content attributes or defaults; after hydration the server-rendered ones are removed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	async test({ target, assert }) {
		// the removal during hydration may be deferred
		await new Promise((resolve) => setTimeout(resolve, 0));
		const [text, checkbox] = target.querySelectorAll('input');
		const textarea = target.querySelector('textarea');
		assert.equal(text.getAttribute('value'), null);
		assert.equal(text.value, 'a');
		assert.equal(text.defaultValue, '');
		assert.equal(checkbox.hasAttribute('checked'), false);
		assert.equal(checkbox.checked, true);
		assert.equal(checkbox.defaultChecked, false);
		assert.equal(textarea.value, 'a');
		assert.equal(textarea.defaultValue, '');
	}
});
