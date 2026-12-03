import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.reference"],
	description: "Effective keyframes step 4 tokenizes the declaration value, so white space between the property name and the colon does not prevent the rewrite: in '.c { animation :drop 1s; }' the reference drop refers to the scoped keyframes name (expected failure: the reference starts scanning one character after the property name, reads the token ':drop' and leaves drop unchanged, so .c refers to keyframes that do not exist)",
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
		assert.notEqual(name, 'drop');
		assert.ok(kf(document).includes(name));
		assert.equal(anim(target.querySelector('.b')), name);
		assert.equal(anim(target.querySelector('.c')), name);
	}
});
