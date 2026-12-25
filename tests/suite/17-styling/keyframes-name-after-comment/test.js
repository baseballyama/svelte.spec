import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.keyframes.reference'],
	description: 'A comment between @keyframes and the name is not part of the name: the renamed at-rule and the rewritten reference use the same name (expected failure: the reference inserts the prefix before the comment, so the declaration refers to keyframes that do not exist)',
	kind: 'runtime',

	test({ target, assert, window, document }) {
		/** @type {string[]} */
		const names = [];
		for (const sheet of document.styleSheets) {
			for (const rule of /** @type {any} */ (sheet).cssRules) {
				if (rule.type === 7) names.push(rule.name.replace(/\/\*.*?\*\//g, ' ').trim());
			}
		}
		for (const sel of ['.a', '.b']) {
			const name = window.getComputedStyle(target.querySelector(sel)).animationName;
			assert.ok(names.includes(name), `${name} is not one of ${JSON.stringify(names)}`);
		}
	}
});
