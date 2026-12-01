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

export default defineTest({
	spec: ["style.custom-property"],
	description: "A style: directive whose name starts with -- sets the custom property with that exact name",
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [["--My-Var: x","--columns: 3"]]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['--My-Var: x', '--columns: 4']]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [["--My-Var: x","--columns: 3"]]);
	}
});
