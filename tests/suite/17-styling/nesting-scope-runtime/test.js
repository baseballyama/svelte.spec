import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.nesting.scope","css.nesting.implicit"],
	description: "& refers to the scoped parent: &.on applies (outline-style, which is not inherited) to the component's own div once it has the class on, and not to a div.on rendered by a child component; a nested rule without & is a scoped descendant; &.on does not receive the scope requirement a second time, so its specificity (0,2,1) ties with the later :global(div.on.k) rule, which wins the color",
	kind: 'runtime',
	warnings: ["css_unused_selector"],

	test({ target, assert, window, flushSync }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const div = /** @type {Element} */ (target.querySelector('div.own'));
		const childDiv = /** @type {Element} */ (target.querySelector('div:not(.own)'));
		assert.equal(cs(/** @type {Element} */ (target.querySelector('span'))).fontWeight, '700');
		assert.notEqual(cs(/** @type {Element} */ (target.querySelector('.child'))).fontWeight, '700');
		assert.equal(cs(div).color, 'rgb(0, 0, 0)');
		assert.notEqual(cs(div).outlineStyle, 'dotted');
		// a div.on.k of another component: only the global rule applies
		assert.equal(cs(childDiv).color, 'rgb(0, 128, 0)');
		assert.notEqual(cs(childDiv).outlineStyle, 'dotted');
		/** @type {HTMLButtonElement} */ (target.querySelector('button')).click();
		flushSync();
		assert.equal(cs(div).outlineStyle, 'dotted');
		assert.equal(cs(div).color, 'rgb(0, 128, 0)');
		assert.notEqual(cs(childDiv).outlineStyle, 'dotted');
	}
});
