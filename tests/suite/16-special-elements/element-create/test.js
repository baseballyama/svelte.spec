import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.create', 'svelte-element.hydrate'],
	description: 'svelte:element renders an element with the tag name, attributes and content; HTML names are lowercased',
	kind: 'runtime',
	html: '<section class="box" data-x="1">content <b>bold</b></section><div id="upper"></div>',
	warnings: ['svelte_element_invalid_this'],
	test({ target, assert }) {
		assert.equal(target.querySelectorAll('section').length, 1);
		assert.equal(target.querySelector('#upper').localName, 'div');
	}
});
