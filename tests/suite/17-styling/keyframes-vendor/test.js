import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.vendor","css.keyframes.reference"],
	description: "Vendor-prefixed keyframes are local keyframes: the @-webkit-keyframes at-rule is renamed; references in global rules and in upper-case properties are rewritten",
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
		const own = anim(target.querySelector('p'));
		assert.notEqual(own, 'wobble');
		assert.ok(kf(document).includes(own));
		assert.ok(!kf(document).includes('wobble'));
		assert.equal(anim(target.querySelector('.child')), own);
	}
});
