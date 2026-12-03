import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.scope.only-own-elements", "css.scope.own-elements"],
	description: "Scoped rules of a child component do not apply to elements that the parent passes as children, as a snippet prop or into a legacy slot, even though the child renders them inside its own elements; they apply only to the child's own elements",
	kind: 'runtime',

	test({ target, assert, window }) {
		const cs = (/** @type {string} */ sel) => window.getComputedStyle(/** @type {Element} */ (target.querySelector(sel)));
		assert.equal(cs('.wrapper').color, 'rgb(0, 0, 255)');
		assert.equal(cs('.slotted-own').color, 'rgb(0, 0, 255)');
		for (const sel of ['.passed', '.snippet', '.slot']) {
			assert.equal(cs(sel).color, 'rgb(0, 0, 0)', sel);
			assert.notEqual(cs(sel).fontStyle, 'italic', sel);
			assert.notEqual(cs(sel).fontWeight, '700', sel);
		}
	}
});
