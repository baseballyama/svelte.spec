import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.unused-exempt", "css.keyframes.reference"],
	description: "A local keyframes at-rule that no element of the component uses is kept in the effective style sheet, and a global rule that applies to an element of a child component refers to it by its scoped name",
	kind: 'runtime',

	test({ target, assert, window, document }) {
		/** @type {string[]} */
		const names = [];
		const visit = (/** @type {any} */ rules) => {
			for (const r of rules) {
				if (r.type === 7) names.push(r.name);
				if (r.cssRules) visit(r.cssRules);
			}
		};
		for (const s of document.styleSheets) visit(s.cssRules);
		const anim = window.getComputedStyle(/** @type {Element} */ (target.querySelector('.child'))).animationName;
		assert.notEqual(anim, 'k');
		assert.equal(names.length, 1);
		assert.equal(names[0], anim);
	}
});
