import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.global-prefix","css.keyframes.unknown"],
	description: "-global- keyframes keep the name without the prefix, usable from other components",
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
		assert.ok(kf(document).includes('fade'));
		assert.ok(!kf(document).includes('-global-fade'));
		assert.equal(anim(target.querySelector('p')), 'fade');
	}
});
