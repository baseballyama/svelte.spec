import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.specificity-is"],
	description: "Scope requirements inside :has(...) and :not(...) do not add specificity when the (0,1,0) is already added outside: p:has(.x) has specificity (0,2,1) and p:not(.a .b) (0,3,1), so the later global rules of equal specificity win",
	kind: 'runtime',

	test({ target, assert, window }) {
		const color = (/** @type {string} */ sel) => window.getComputedStyle(/** @type {Element} */ (target.querySelector(sel))).color;
		assert.equal(color('.one'), 'rgb(0, 128, 0)');
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('.two'))).fontStyle, 'normal');
	}
});
