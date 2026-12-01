import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.has","css.scope.own-elements"],
	description: ":has(...) is evaluated at runtime against scoped descendants",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const div = target.querySelector('div');
		assert.equal(color(div), 'rgb(0, 0, 0)');
		target.querySelector('button').click();
		flushSync();
		assert.equal(color(div), 'rgb(255, 0, 0)');
	}
});
