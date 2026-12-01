import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements", "css.analysis.type"],
	description: "A svelte:element bears the scope, also after its tag changes; type selectors then apply according to the new tag",
	kind: 'runtime',

	test({ target, assert, window, flushSync }) {
		const style = (/** @type {Element} */ el) => window.getComputedStyle(el);
		let el = target.querySelector('.x');
		assert.equal(el.localName, 'p');
		assert.equal(style(el).color, 'rgb(255, 0, 0)');
		assert.equal(style(el).fontWeight, '700');
		target.querySelector('button').click();
		flushSync();
		el = target.querySelector('.x');
		assert.equal(el.localName, 'span');
		assert.equal(style(el).color, 'rgb(255, 0, 0)');
		assert.equal(style(el).fontWeight, '400');
	}
});
