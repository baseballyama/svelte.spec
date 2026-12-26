import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.scope.descendant'],
	description: 'A relative selector that is a single :is(...) receives no scope requirement itself, so :is(:global(div)) matches a div of another component',
	kind: 'runtime',
	warnings: ['css_unused_selector'],

	test({ target, assert, window }) {
		const style = window.getComputedStyle(target.querySelector('p'));
		assert.equal(style.color, 'rgb(255, 0, 0)');
		assert.notEqual(style.backgroundColor, 'rgb(255, 0, 0)');
	}
});
