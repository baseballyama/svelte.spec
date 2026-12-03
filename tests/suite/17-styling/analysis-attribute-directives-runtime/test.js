import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.attribute-directives","css.analysis.attribute-open"],
	description: "Rules whose attribute selectors are provided only by bind: and style: directives are kept and the elements are scoped, so they apply when the attribute appears at runtime (bind:value sets the value property, not the attribute, so the attribute is set by the test)",
	kind: 'runtime',

	test({ target, assert, window, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const input = /** @type {HTMLInputElement} */ (target.querySelector('input'));
		const details = /** @type {HTMLElement} */ (target.querySelector('details'));
		const p = /** @type {HTMLElement} */ (target.querySelector('p'));
		assert.equal(color(details), 'rgb(0, 0, 0)');
		assert.equal(color(p), 'rgb(0, 0, 0)');
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(color(details), 'rgb(255, 0, 0)');
		assert.equal(color(p), 'rgb(255, 0, 0)');
		assert.equal(color(input), 'rgb(0, 0, 0)');
		input.setAttribute('value', 'a');
		assert.equal(color(input), 'rgb(255, 0, 0)');
	}
});
