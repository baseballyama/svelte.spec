import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.reference"],
	description: "References in vendor-prefixed animation and animation-name declarations (-webkit-animation-name, -webkit-animation, in any letter case) are rewritten to the scoped keyframes name (jsdom maps the -webkit- properties to animation-name)",
	kind: 'runtime',

	test({ target, assert, window, document }) {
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
		const name = anim(target.querySelector('.a'));
		assert.notEqual(name, 'spin');
		assert.ok(kf(document).includes(name));
		assert.equal(anim(target.querySelector('.b')), name);
		assert.equal(anim(target.querySelector('.c')), name);
	}
});
