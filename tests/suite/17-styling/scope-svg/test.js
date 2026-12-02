import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements","css.analysis.type"],
	description: "SVG elements of the component bear the scope, with static, dynamic or no class attribute (ported from the reference test runtime-legacy/svg-with-style)",
	kind: 'runtime',
	props: { x: 'bar' },

	test({ target, assert, window, document, flushSync, tick, mode }) {
		for (const c of target.querySelectorAll('circle')) assert.equal(window.getComputedStyle(c).fill, 'rgb(255, 0, 0)');
	}
});
