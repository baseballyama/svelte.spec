import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.wrapper","css.custom-property.inherit","css.custom-property.server"],
	description: "Custom properties work when components are compiled with hmr (ported from the reference test hydration/css-props-hmr)",
	kind: 'runtime',
	compileOptions: { hmr: true },
	html: '<svelte-css-wrapper style="display: contents; --color: red;"><h1>Hello</h1></svelte-css-wrapper>',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('h1'))).color, 'rgb(255, 0, 0)');
	}
});
