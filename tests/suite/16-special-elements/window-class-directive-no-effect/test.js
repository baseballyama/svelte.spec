import { defineTest } from '#harness';

/** @param {Document} document */
function check(document, assert) {
	assert.equal(document.body.getAttribute('class'), null);
	assert.equal(document.body.getAttribute('style'), null);
	assert.equal(document.documentElement.getAttribute('class'), null);
	assert.equal(document.documentElement.getAttribute('style'), null);
}

export default defineTest({
	spec: ['svelte-window.class-directive-ignored'],
	description: 'class: and style: directives on svelte:window, svelte:body and svelte:document have no effect, initially and after their values change',
	kind: 'runtime',
	html: '<button>toggle</button>',
	test({ target, document, flushSync, assert }) {
		check(document, assert);
		const button = target.querySelector('button');
		button.click();
		flushSync();
		check(document, assert);
		button.click();
		flushSync();
		check(document, assert);
	}
});
