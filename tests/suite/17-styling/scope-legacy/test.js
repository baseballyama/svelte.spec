import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements","css.scope.only-own-elements","css.scope.mark-stable","css.analysis.class-directive"],
	description: "Scoping in a legacy-mode component, before and after class changes",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const [own, child] = target.querySelectorAll('p');
		assert.equal(cs(own).color, 'rgb(255, 0, 0)');
		assert.notEqual(cs(child).color, 'rgb(255, 0, 0)');
		assert.notEqual(cs(child).fontWeight, '700');
		/** @type {HTMLButtonElement} */ (target.querySelector('button')).click();
		flushSync();
		assert.equal(cs(own).color, 'rgb(0, 0, 255)');
		assert.equal(cs(own).fontWeight, '700');
	}
});
