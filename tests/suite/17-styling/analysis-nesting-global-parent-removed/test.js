import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.analysis.nesting-global-parent', 'css.scope.unused'],
	description: 'A nested rule in a rule with a global selector is removed with an outer rule whose selector is unused',
	kind: 'runtime',
	warnings: ['css_unused_selector'],

	test({ target, assert, window }) {
		const p = /** @type {Element} */ (target.querySelector('.zzz .x.bar'));
		assert.notEqual(window.getComputedStyle(p).color, 'rgb(255, 0, 0)');
	}
});
