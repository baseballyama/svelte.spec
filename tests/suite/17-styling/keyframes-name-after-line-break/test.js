import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.keyframes.scoped', 'css.keyframes.reference'],
	description: 'White space between @keyframes and the name can be a tab or a line break: the at-rule is kept with the scoped name that references use',
	kind: 'runtime',

	test({ target, assert, window, document }) {
		const names = [...document.styleSheets].flatMap((s) => [...s.cssRules]).flatMap((r) => (r.type === 7 ? [r.name] : []));
		assert.equal(names.length, 1);
		assert.equal(window.getComputedStyle(target.querySelector('p')).animationName, names[0]);
	}
});
