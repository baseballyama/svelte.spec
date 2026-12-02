import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nested-style.as-is","css.nested-style.server","css.nested-style.raw-text"],
	description: "A nested style element is output as written, next to a nested script element, and applies to the document (ported from the reference test runtime-legacy/script-style-non-top-level)",
	kind: 'runtime',
	html: '<div><style>div { color: red; }</style><script>`<>`</script></div>',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('div'))).color, 'rgb(255, 0, 0)');
	}
});
