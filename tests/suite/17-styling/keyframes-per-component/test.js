import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.per-component"],
	description: "Two components with keyframes of the same name get different names",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync }) {
		const color = (/** @type {Element} */ el) => window.getComputedStyle(el).color;
		const kf = (/** @type {Document} */ doc) => {
			/** @type {string[]} */
			const names = [];
			const visit = (/** @type {any} */ rules) => {
				for (const r of rules) {
					if (r.type === 7) names.push(r.name);
					if (r.cssRules) visit(r.cssRules);
				}
			};
			for (const s of doc.styleSheets) visit(s.cssRules);
			return names;
		};
		const anim = (/** @type {Element} */ el) => window.getComputedStyle(el).animationName;
		const a = anim(target.querySelector('.a'));
		const b = anim(target.querySelector('.b'));
		assert.notEqual(a, b);
		assert.ok(kf(document).includes(a));
		assert.ok(kf(document).includes(b));
	}
});
