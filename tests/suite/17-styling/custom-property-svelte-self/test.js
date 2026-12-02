import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.custom-property.wrapper","css.custom-property.nullish","css.custom-property.server"],
	description: "svelte:self with a custom property attribute is wrapped like other components; a null value is not set on the inner wrapper",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const wrappers = /** @type {NodeListOf<HTMLElement>} */ (target.querySelectorAll('svelte-css-wrapper'));
		assert.equal(wrappers.length, 2);
		assert.equal(wrappers[0].style.display, 'contents');
		assert.equal(wrappers[0].style.getPropertyValue('--c'), 'red');
		assert.equal(wrappers[1].parentElement, wrappers[0]);
		assert.equal(wrappers[1].style.display, 'contents');
		assert.equal(wrappers[1].style.getPropertyValue('--c'), '');
		assert.deepEqual([...target.querySelectorAll('p')].map((p) => p.textContent), ['2', '1', '0']);
	},

	testServer({ html, head, assert }) {
		assert.equal((html.match(/<svelte-css-wrapper style="display: contents;/g) ?? []).length, 2);
		assert.equal((html.match(/--c: red;/g) ?? []).length, 1);
	}
});
