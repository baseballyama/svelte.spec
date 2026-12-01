import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.option-alone', 'ce.compile.define'],
	description: 'svelte:options customElement with a tag makes a custom element component and defines the tag even when the customElement compile option is false (client only: the class exists only on the client)',
	kind: 'runtime',
	modes: ['client'],
	warnings: ['options_missing_custom_element'],

	test({ assert, instance }) {
		assert.equal(typeof instance.element, 'function');
		assert.equal(customElements.get('ce-t-option-alone'), instance.element);
	}
});
