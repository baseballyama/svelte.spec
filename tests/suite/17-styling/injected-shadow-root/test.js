import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.injected.shadow-root"],
	description: "A component mounted in a shadow tree appends its style sheet to the shadow root (no server mode: mount() is called from an attachment, which server rendering does not run)",
	kind: 'runtime',
	modes: ["client", "hydrate"],

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		flushSync();
		const root = target.querySelector('div').shadowRoot;
		assert.equal(root.querySelectorAll('style').length, 1);
		assert.equal(document.head.querySelectorAll('style').length, 0);
		assert.equal(color(root.querySelector('p')), 'rgb(255, 0, 0)');
	}
});
