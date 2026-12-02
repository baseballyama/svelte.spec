import { defineTest } from '#harness';

// the declarations of the inline style of every element matching selector, as sorted 'name: value[ !important]' strings
const styles = (root, selector) =>
	[...root.querySelectorAll(selector)].map((el) =>
		[...el.style]
			.map((name) => `${name}: ${el.style.getPropertyValue(name)}${el.style.getPropertyPriority(name) ? " !important" : ""}`)
			.sort()
	);
const parse = (html) => {
	const template = document.createElement("template");
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ['style.text-value', 'style.update', 'style.spread'],
	description: 'A style: directive value mixing text and an expression, on an element with a spread attribute, is updated when the expression changes',
	kind: 'runtime',
	props: { id: 'x' },
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'div'), [['background-color: rgb(255, 0, 0)']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(styles(target, 'div'), [['background-color: rgb(128, 0, 0)']]);
		assert.equal(target.querySelector('div').id, 'x');
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'div'), [['background-color: rgb(255, 0, 0)']]);
	}
});
