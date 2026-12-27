import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass'],
	description: 'Server rendering evaluates the CSS custom properties of a component element, in source order, before its other attributes',
	kind: 'ssr',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['x', 'y', 'a', 'b', 'child']);
	}
});
