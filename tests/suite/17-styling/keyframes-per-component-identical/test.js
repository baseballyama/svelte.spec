import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.per-component"],
	description: "Two components with different filenames and identical style sheets that define keyframes of the same name get different scoped keyframes names",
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
		const [pa, pb] = target.querySelectorAll('p');
		const a = anim(pa);
		const b = anim(pb);
		assert.notEqual(a, 'spin');
		assert.notEqual(b, 'spin');
		assert.notEqual(a, b);
		assert.ok(kf(document).includes(a));
		assert.ok(kf(document).includes(b));
	}
});
