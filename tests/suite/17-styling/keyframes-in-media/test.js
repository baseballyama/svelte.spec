import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.scoped","css.keyframes.reference"],
	description: "Keyframes inside @media are local keyframes, and references to them are rewritten",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		/** @type {string[]} */
		const names = [];
		const visit = (/** @type {any} */ rules) => {
			for (const r of rules) {
				if (r.type === 7) names.push(r.name);
				if (r.cssRules) visit(r.cssRules);
			}
		};
		for (const s of document.styleSheets) visit(s.cssRules);
		assert.equal(names.length, 1);
		assert.notEqual(names[0], 'pulse');
		assert.equal(window.getComputedStyle(/** @type {Element} */ (target.querySelector('p'))).animationName, names[0]);
	}
});
