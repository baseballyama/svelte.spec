import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute-open"],
	description: "An [open] rule for details and dialog elements without a static open attribute is kept, so it applies once the element is opened at runtime",
	kind: 'runtime',

	test({ target, assert, window }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const details = /** @type {HTMLElement} */ (target.querySelector('details'));
		const dialog = /** @type {HTMLElement} */ (target.querySelector('dialog'));
		assert.equal(color(details), 'rgb(0, 0, 0)');
		details.setAttribute('open', '');
		dialog.setAttribute('open', '');
		assert.equal(color(details), 'rgb(255, 0, 0)');
		assert.equal(color(dialog), 'rgb(255, 0, 0)');
	}
});
