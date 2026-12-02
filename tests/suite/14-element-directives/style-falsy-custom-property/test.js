import { defineTest } from '#harness';

// the declarations of the inline style of every element matching selector, as sorted 'name: value[ !important]' strings
const styles = (root, selector) =>
	[...root.querySelectorAll(selector)].map((el) =>
		[...el.style]
			.map((name) => `${name}: ${el.style.getPropertyValue(name)}${el.style.getPropertyPriority(name) ? ' !important' : ''}`)
			.sort()
	);
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

const check = (assert, root) => {
	assert.deepEqual(styles(root, 'p'), [['--a: 0'], ['--b: false'], [], [], [], ['--f: NaN']]);
	assert.deepEqual([...root.querySelectorAll('p')].map((p) => p.hasAttribute('style')), [true, true, false, false, false, true]);
};

export default defineTest({
	spec: ['style.absent', 'style.set', 'style.no-attribute', 'style.server'],
	description: 'For custom properties, 0, false and NaN are set as Strings, while the empty String, undefined and null set nothing and leave no style attribute',
	kind: 'runtime',
	test({ target, assert }) {
		check(assert, target);
	},
	testServer({ html, assert }) {
		check(assert, parse(html));
	}
});
