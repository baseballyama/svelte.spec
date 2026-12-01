import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.dynamic-component", "css.custom-property.wrapper", "css.custom-property.server", "css.custom-property.inherit"],
	description: "Custom property attributes on a dynamic component wrap it, and the wrapper and its custom properties are kept when the component changes",
	kind: 'runtime',
	html: '<button>switch</button><svelte-css-wrapper style="display: contents; --color: red;"><p class="a">a</p></svelte-css-wrapper>',

	test({ target, assert, window, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const wrapper = target.querySelector('svelte-css-wrapper');
		assert.equal(color(target.querySelector('.a')), 'rgb(255, 0, 0)');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(
			target.innerHTML,
			'<button>switch</button><svelte-css-wrapper style="display: contents; --color: red;"><p class="b">b</p></svelte-css-wrapper>'
		);
		assert.equal(target.querySelector('svelte-css-wrapper'), wrapper);
		assert.equal(color(target.querySelector('.b')), 'rgb(255, 0, 0)');
	}
});
