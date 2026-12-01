import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.class-directive-ignored'],
	description: 'class: and style: directives on svelte:body and svelte:document have no effect',
	kind: 'runtime',
	html: '<p>x</p>',
	test({ document, assert }) {
		assert.equal(document.body.getAttribute('class'), null);
		assert.equal(document.body.getAttribute('style'), null);
		assert.equal(document.documentElement.getAttribute('class'), null);
	}
});
