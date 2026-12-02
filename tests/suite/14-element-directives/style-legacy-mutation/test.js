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
	spec: ['style.update', 'style.text-value', 'legacy.state.mutation'],
	description: 'In legacy mode, mutating a property of an object read by a style: directive value (here from a reactive statement) updates the property; the style attribute declarations are kept',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [['background-color: green', 'font-size: 12px']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['background-color: green', 'font-size: 50px']]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [['background-color: green', 'font-size: 12px']]);
	}
});
