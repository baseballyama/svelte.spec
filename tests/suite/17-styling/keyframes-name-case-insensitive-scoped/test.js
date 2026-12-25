import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.keyframes.scoped', 'css.keyframes.reference'],
	description: 'The keyframes of an at-rule whose name is not written in lower case are scoped, and references to them follow',
	kind: 'runtime',

	test({ target, assert, window }) {
		const name = window.getComputedStyle(target.querySelector('p')).animationName;
		assert.notEqual(name, '');
		assert.notEqual(name, 'pulse');
	}
});
