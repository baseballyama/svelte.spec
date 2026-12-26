import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.injected.client'],
	description: 'The style sheet of an injected component is added to the head also when the document has a form named host, which makes document.host refer to the form',
	kind: 'runtime',
	isolate: true, // the exception of append_styles leaves the flush of svelte 5.59.2, which leaves its batch behind (sec-annex-f-css-root-host)

	test({ target, assert, document, window }) {
		assert.equal(document.head.querySelectorAll('style').length, 1);
		assert.equal(window.getComputedStyle(target.querySelector('p')).color, 'rgb(255, 0, 0)');
	}
});
