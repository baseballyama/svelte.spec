import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.root"],
	description: ":root is not scoped; :root p scopes p; :root:has(...) scopes the argument",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		assert.equal(color(target.querySelector('.own')), 'rgb(255, 0, 0)');
		assert.equal(color(target.querySelector('.child')), 'rgb(0, 0, 0)');
		assert.equal(window.getComputedStyle(document.documentElement).getPropertyValue('--flag').trim(), 'yes');
	}
});
