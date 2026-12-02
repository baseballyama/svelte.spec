import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements","css.analysis.class-static"],
	description: "Custom elements written as elements or as svelte:element bear the scope (ported from the reference test runtime-runes/svelte-element-custom-element-css-hash)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const els = target.querySelectorAll('custom-element');
		assert.equal(els.length, 2);
		for (const el of els) assert.equal(window.getComputedStyle(el).color, 'rgb(255, 0, 0)');
	}
});
