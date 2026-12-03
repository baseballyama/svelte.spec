import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.root"],
	description: ":root is not scoped; :root p scopes p; :root:has(.k) scopes .k, so an element of a child component with class k does not match until the component's own element gets class k",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const flag = () => window.getComputedStyle(document.documentElement).getPropertyValue('--flag').trim();
		assert.equal(color(/** @type {Element} */ (target.querySelector('.own'))), 'rgb(255, 0, 0)');
		assert.equal(color(/** @type {Element} */ (target.querySelector('.child'))), 'rgb(0, 0, 0)');
		assert.equal(flag(), '');
		target.querySelector('button')?.click();
		flushSync();
		assert.equal(flag(), 'yes');
	}
});
