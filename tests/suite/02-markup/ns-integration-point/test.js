import { defineTest } from '#harness';

export default defineTest({
	spec: ['ns.foreign-breakout.render', 'ns.foreign-breakout'],
	description:
		'Elements inside SVG and MathML integration points (desc, title, mi, mtext) are rendered and updated in place; their namespace is implementation-defined, so only their parents and texts are checked',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const check = (text) => {
			for (const [child, parent] of [['x-a', 'desc'], ['i', 'title'], ['b', 'mi'], ['span', 'mtext']]) {
				const el = [...target.querySelectorAll('*')].filter((el) => el.localName === child);
				assert.equal(el.length, 1, child);
				assert.equal(el[0].parentNode.localName, parent, child);
				assert.equal(el[0].textContent, text, child);
			}
		};
		check('0');
		target.querySelector('button')?.click();
		flushSync();
		check('1');
	}
});
