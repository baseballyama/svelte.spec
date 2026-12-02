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
	assert.deepEqual([...root.querySelectorAll('p')].map((p) => p.textContent), ['red', 'blue', 'none', 'none']);
	assert.deepEqual(styles(root, 'p'), [['color: red'], ['color: blue'], [], []]);
	assert.deepEqual([...root.querySelectorAll('p')].map((p) => p.hasAttribute('style')), [true, true, false, false]);
};

export default defineTest({
	spec: ['style.set', 'style.no-attribute', 'style.server'],
	description: 'A style attribute whose value is null or undefined contributes no declaration: the style: directive still sets its property, and with an absent directive value the element has no style attribute',
	kind: 'runtime',
	test({ target, assert }) {
		check(assert, target);
	},
	testServer({ html, assert }) {
		check(assert, parse(html));
	}
});
