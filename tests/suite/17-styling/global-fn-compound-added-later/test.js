import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.global.fn-compound","css.scope.mark"],
	description: "A :global(...) part of a compound selector matches a class or attribute added outside the template, the rest of the compound staying scoped (ported from the reference tests css/global-with-class and css/global-with-data-attribute)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const cs = (/** @type {Element} */ el) => window.getComputedStyle(el);
		const div = /** @type {Element} */ (target.querySelector('div'));
		const span = /** @type {Element} */ (target.querySelector('span'));
		const p = /** @type {Element} */ (target.querySelector('p'));
		assert.notEqual(cs(div).color, 'rgb(0, 0, 255)');
		div.classList.add('blue');
		span.classList.add('blue', 'bg');
		p.setAttribute('data-state', 'checked');
		assert.equal(cs(div).color, 'rgb(0, 0, 255)');
		assert.equal(cs(span).color, 'rgb(0, 0, 255)');
		assert.equal(cs(span).backgroundColor, 'rgb(255, 0, 0)');
		assert.equal(cs(p).backgroundColor, 'rgb(255, 0, 0)');
	}
});
