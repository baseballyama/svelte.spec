import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.fn","css.scope.descendant","css.scope.specificity"],
	description: "Global relative selectors before the subject match elements of other components, while the subject must belong to the component (ported from the reference tests css/omit-scoping-attribute-descendant-global-outer, -global-outer-multiple and css/local-inside-global)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const [inSection, inDiv, top] = target.querySelectorAll('p');
		assert.equal(cs(inSection).color, 'rgb(0, 0, 255)');
		assert.equal(cs(inDiv).color, 'rgb(255, 0, 0)');
		assert.equal(cs(inSection).fontWeight, '700');
		assert.equal(cs(inDiv).fontWeight, '700');
		assert.notEqual(cs(top).color, 'rgb(255, 0, 0)');
		assert.notEqual(cs(top).fontWeight, '700');
	}
});
