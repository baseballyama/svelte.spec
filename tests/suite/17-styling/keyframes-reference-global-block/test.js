import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.reference"],
	description: "Effective keyframes step 4: a reference to a local keyframes name in a rule inside a global block is rewritten to the scoped keyframes name, so an element of another component that the global rule matches uses the component's keyframes",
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
		const name = anim(target.querySelector('.own'));
		assert.notEqual(name, 'fade');
		assert.ok(kf(document).includes(name));
		assert.ok(!kf(document).includes('fade'));
		assert.equal(anim(target.querySelector('.g')), name);
	}
});
