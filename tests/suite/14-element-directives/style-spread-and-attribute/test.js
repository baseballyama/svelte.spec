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
	spec: ['style.spread', 'style.precedence', 'style.update', 'style.no-attribute'],
	description: 'With a style attribute and a spread attribute, the later of the two in source order gives the base style, and style: directives apply on top of it and keep precedence after each update',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const [none, spread, attribute, purple] = target.querySelectorAll('button');
		assert.deepEqual(styles(target, 'p'), [['color: green'], []]);
		assert.equal(target.querySelectorAll('p')[1].hasAttribute('style'), false);
		none.click();
		flushSync();
		assert.deepEqual(styles(target, 'p')[0], []);
		spread.click();
		flushSync();
		assert.deepEqual(styles(target, 'p')[0], ['padding-top: 30px']);
		attribute.click();
		flushSync();
		assert.deepEqual(styles(target, 'p')[0], ['background-color: green']);
		purple.click();
		flushSync();
		assert.deepEqual(styles(target, 'p')[0], ['background-color: green', 'color: purple']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [['color: green'], []]);
	}
});
