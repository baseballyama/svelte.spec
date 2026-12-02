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

const expected = (w) => [['color: red'], ['width: ' + w], ['color: red'], ['width: ' + w]];

export default defineTest({
	spec: ['style.set', 'style.shorthand', 'style.update', 'style.server'],
	description: 'With experimental.async, style: directives (expression and shorthand) reading state declared after a top-level await render on the server and the client and update',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick }) {
		await tick();
		assert.equal(target.querySelectorAll('button').length, 2);
		assert.deepEqual(styles(target, 'div'), expected('100px'));
		target.querySelectorAll('button')[1].click();
		await tick();
		assert.deepEqual(styles(target, 'div'), expected('2px'));
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'div'), expected('100px'));
	}
});
