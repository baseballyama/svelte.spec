import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.scope.unused-removal', 'css.scope.own-elements'],
	description: 'Removing an unused complex selector that starts or ends with :global(...) from a selector list keeps the used complex selectors of the list and the other rules (expected failure: the reference leaves its comment around the removed selector unopened or unclosed, so the CSS is invalid and the rule, or the rest of the style sheet, is dropped)',
	kind: 'runtime',
	warnings: ['css_unused_selector', 'css_unused_selector'],

	test({ target, assert, window }) {
		const colors = [...target.querySelectorAll('span, em, div, b')].map((el) => window.getComputedStyle(el).color);
		assert.deepEqual(colors, ['rgb(255, 0, 0)', 'rgb(255, 0, 0)', 'rgb(255, 0, 0)', 'rgb(255, 0, 0)']);
	}
});
