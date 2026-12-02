import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.own-elements","css.scope.only-own-elements","css.scope.mark-stable"],
	description: "Scoping is the same in dev mode",
	kind: 'runtime',
	compileOptions: { dev: true },

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const [own, child] = target.querySelectorAll('p');
		assert.equal(cs(own).color, 'rgb(255, 0, 0)');
		assert.notEqual(cs(child).color, 'rgb(255, 0, 0)');
		/** @type {HTMLButtonElement} */ (target.querySelector('button')).click();
		flushSync();
		assert.equal(cs(own).fontWeight, '700');
		assert.equal(cs(own).color, 'rgb(255, 0, 0)');
	}
});
