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

const initial = [['left: 1px'], ['--X: 1', '--x: 2', 'color: green']];

export default defineTest({
	spec: ['style.precedence', 'style.server', 'style.update'],
	description: 'A declaration of the style attribute is discarded when its property name, converted to ASCII lowercase, is the CSS name of a style: directive; a custom property in the style attribute is compared with its case kept (StyleDeclarations step 3.a)',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), initial);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['left: 1px'], ['--X: 1', '--x: 2']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), initial);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), initial);
	}
});
