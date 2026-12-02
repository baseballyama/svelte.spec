import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.keyframes.reference","css.keyframes.unknown"],
	description: "Every keyframes name in a comma-separated animation list is rewritten, including a name that is a keyword elsewhere; unknown names are kept (ported from the reference test css/animations)",
	kind: 'runtime',

	test({ target, assert, window, document, flushSync, tick, mode }) {
		const kf = () => {
			/** @type {string[]} */
			const names = [];
			const visit = (/** @type {any} */ rules) => {
				for (const r of rules) {
					if (r.type === 7) names.push(r.name);
					if (r.cssRules) visit(r.cssRules);
				}
			};
			for (const s of document.styleSheets) visit(s.cssRules);
			return names;
		};
		const names = kf();
		assert.equal(names.length, 2);
		assert.ok(!names.includes('a') && !names.includes('animation'));
		const h1 = window.getComputedStyle(/** @type {Element} */ (target.querySelector('h1'))).animationName.split(', ');
		assert.deepEqual(h1, names);
		const p = window.getComputedStyle(/** @type {Element} */ (target.querySelector('p'))).animationName.split(', ');
		assert.deepEqual(p, [names[0], 'b', names[1]]);
	}
});
