import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.cdo-cdc"],
	description: "Rules between <!-- and --> at the top level of the style sheet apply (ported from the reference test css/comment-html-wrapped)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('h1'))).color, 'rgb(255, 0, 0)');
	}
});
