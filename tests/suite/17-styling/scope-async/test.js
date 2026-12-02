import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements","css.analysis.class-dynamic"],
	description: "With experimental.async, elements rendered after awaiting bear the scope",
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		await tick();
		assert.equal(cs(/** @type {Element} */ (target.querySelector('p'))).color, 'rgb(255, 0, 0)');
		/** @type {HTMLButtonElement} */ (target.querySelector('button')).click();
		await tick();
		await tick();
		const spans = target.querySelectorAll('span');
		assert.equal(spans.length, 2);
		for (const s of spans) assert.equal(cs(s).fontWeight, '700');
	}
});
