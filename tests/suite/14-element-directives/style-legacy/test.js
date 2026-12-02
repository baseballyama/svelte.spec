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
	spec: ['style.set', 'style.shorthand', 'style.absent', 'style.custom-property', 'style.text-value', 'style.update', 'style.server', 'style.hydrate'],
	description: 'In legacy mode style: directives with expression, shorthand, text and mixed values, and custom properties, set properties and update or remove them when the variables they read are reassigned',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [
			['color: red', 'font-weight: 700', 'width: 65px'],
			['--border-color: red', 'background-color: red'],
			['--border: 100px 0 pink', 'color: green', 'transform: translateX(45px)'],
			['color: red']
		]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [
			['color: pink', 'font-weight: 100', 'position: absolute', 'width: 100vh'],
			['--border-color: pink'],
			['--border: 20px 0 yellow', 'color: green', 'transform: translateX(100%)'],
			['color: pink']
		]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [
			['color: red', 'font-weight: 700', 'width: 65px'],
			['--border-color: red', 'background-color: red'],
			['--border: 100px 0 pink', 'color: green', 'transform: translateX(45px)'],
			['color: red']
		]);
	}
});
