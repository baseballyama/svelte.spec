import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.custom-element-props'],
	description: 'When the tag is a custom element, an attribute is set as a property if the element has one; after the tag changes to an HTML element it is set as an attribute (client only: the custom element is defined at runtime)',
	kind: 'runtime',
	modes: ['client'],
	test({ target, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '<x-spec-probe>prop {"a":1}</x-spec-probe>');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<div data="[object Object]"></div>');
	}
});
