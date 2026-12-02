import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.analysis.svelte-head"],
	description: "Elements in svelte:head do not bear the scope, even for a universal selector (ported from the reference test hydration/head-css-no-class)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		assert.equal(cs(/** @type {Element} */ (target.querySelector('div'))).color, 'rgb(255, 0, 0)');
		const meta = /** @type {Element} */ (document.head.querySelector('meta[name=author]'));
		const link = /** @type {Element} */ (document.head.querySelector('link[rel=author]'));
		assert.notEqual(cs(meta).color, 'rgb(255, 0, 0)');
		assert.notEqual(cs(link).color, 'rgb(255, 0, 0)');
	}
});
