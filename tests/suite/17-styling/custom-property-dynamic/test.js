import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.dynamic","css.custom-property.nullish"],
	description: "Custom properties are updated, and nullish or empty values are not set",
	kind: 'runtime',
	html: "<button>a</button> <button>b</button> <svelte-css-wrapper style=\"display: contents; --color: red;\"><p>child</p></svelte-css-wrapper>",

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const wrapper = target.querySelector('svelte-css-wrapper');
		const [a, b] = target.querySelectorAll('button');
		assert.equal(wrapper.style.getPropertyValue('--n'), '');
		a.click();
		flushSync();
		assert.equal(wrapper.style.getPropertyValue('--color'), 'blue');
		assert.equal(wrapper.style.getPropertyValue('--n'), 'x');
		b.click();
		flushSync();
		assert.equal(wrapper.style.getPropertyValue('--color'), '');
		assert.equal(wrapper.style.getPropertyValue('--n'), '');
		assert.equal(wrapper.style.display, 'contents');
	}
});
