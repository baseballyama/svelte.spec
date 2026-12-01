import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements","css.output.external"],
	description: "A scoped rule applies to the elements of the component in blocks and in rendered snippets",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		for (const p of target.querySelectorAll('p')) assert.equal(color(p), 'rgb(255, 0, 0)', p.className);
	}
});
