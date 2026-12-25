import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.keyframes.global-block', 'css.keyframes.global-prefix'],
	description: 'Keyframes inside a :global block whose name begins with -global- lose that prefix, like keyframes outside it',
	kind: 'runtime',

	test({ target, assert, window, document }) {
		const names = [];
		const visit = (rules) => {
			for (const r of rules) {
				if (r.type === 7) names.push(r.name);
				if (r.cssRules) visit(r.cssRules);
			}
		};
		for (const s of document.styleSheets) visit(s.cssRules);
		assert.deepEqual(names, ['pulse']);
		assert.equal(window.getComputedStyle(target.querySelector('p')).animationName, 'pulse');
	}
});
