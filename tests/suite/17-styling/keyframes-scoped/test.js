import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.scoped","css.keyframes.reference"],
	description: "Keyframes are renamed and references in the component follow, before and after the at-rule",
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
		const name = anim(target.querySelector('.a'));
		assert.notEqual(name, 'bounce');
		assert.equal(anim(target.querySelector('.b')), name);
		assert.ok(kf(document).includes(name));
		assert.ok(!kf(document).includes('bounce'));
	}
});
