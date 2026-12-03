import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.where"],
	description: "The argument selectors of :where(...) receive the scope requirement: :where(p) matches the component's own p but not a p of a child component",
	kind: 'runtime',

	test({ target, assert, window }) {
		const weight = (/** @type {Element} */ el) => window.getComputedStyle(el).fontWeight;
		assert.equal(weight(/** @type {Element} */ (target.querySelector('.own'))), '700');
		assert.notEqual(weight(/** @type {Element} */ (target.querySelector('.child'))), '700');
	}
});
