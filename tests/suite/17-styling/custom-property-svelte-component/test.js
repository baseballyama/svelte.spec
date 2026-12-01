import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.dynamic-component", "css.custom-property.wrapper", "css.custom-property.server"],
	description: "Custom property attributes on svelte:component wrap the rendered component",
	kind: 'runtime',
	html: '<svelte-css-wrapper style="display: contents; --color: red;"><p class="a">a</p></svelte-css-wrapper>',

	test({ target, assert, window }) {
		assert.equal(window.getComputedStyle(target.querySelector('.a')).color, 'rgb(255, 0, 0)');
	}
});
