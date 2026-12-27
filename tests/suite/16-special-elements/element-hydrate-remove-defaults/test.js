import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.hydrate', 'attr.runtime.hydration-remove-defaults'],
	description: 'After hydration, a svelte:element whose tag is input has no value and checked content attributes, as after mount; the properties are kept',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert }) {
		const [text, checkbox] = target.children;
		assert.deepEqual([text.value, checkbox.checked], ['x', true]);
		assert.deepEqual([text.hasAttribute('value'), checkbox.hasAttribute('checked')], [false, false]);
	}
});
