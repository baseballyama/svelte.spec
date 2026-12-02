import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.mark","css.analysis.class-dynamic","css.global.fn","css.scope.descendant"],
	description: "With unknown class values, both possible ancestors bear the scope, and global relative selectors at the start match outside the component (ported from the reference tests css/omit-scoping-attribute-global-descendants and -multiple-descendants)",
	kind: 'runtime',
	props: { unknown1: 'root', unknown2: 'whatever' },

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
				const scoped = (/** @type {Element} */ el) => {
					el.classList.add('probe');
					const result = cs(el).outlineStyle === 'dotted';
					el.classList.remove('probe');
					return result;
				};
		assert.equal(cs(/** @type {Element} */ (target.querySelector('p'))).color, 'rgb(255, 0, 0)');
		assert.equal(scoped(/** @type {Element} */ (target.querySelector('div'))), true);
		assert.equal(scoped(/** @type {Element} */ (target.querySelector('section'))), true);
	}
});
