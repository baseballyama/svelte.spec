import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.wrapper","css.custom-property.server","css.custom-property.inherit"],
	description: "Custom property attributes wrap the component in svelte-css-wrapper with display: contents",
	kind: 'runtime',
	html: "<svelte-css-wrapper style=\"display: contents; --color: red; --size: 2px;\"><p>child</p></svelte-css-wrapper> <p>child</p>",

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const wrapper = target.querySelector('svelte-css-wrapper');
		assert.equal(wrapper.style.display, 'contents');
		assert.equal(wrapper.style.getPropertyValue('--color'), 'red');
		const [a, b] = target.querySelectorAll('p');
		assert.equal(color(a), 'rgb(255, 0, 0)');
		assert.equal(color(b), 'rgb(0, 0, 255)');
	}
});
