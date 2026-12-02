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
	spec: ['style.set', 'style.absent', 'style.important', 'style.precedence', 'style.server', 'style.hydrate'],
	description: 'In dev mode style: directives set, remove and override properties as in production mode, on the client, on the server and after hydration',
	kind: 'runtime',
	compileOptions: { dev: true },
	test({ target, assert, flushSync }) {
		assert.deepEqual(styles(target, 'p'), [['color: red', 'left: 1px', 'top: 2px !important']]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(styles(target, 'p'), [['left: 1px', 'top: 2px !important']]);
	},
	testServer({ html, assert }) {
		assert.deepEqual(styles(parse(html), 'p'), [['color: red', 'left: 1px', 'top: 2px !important']]);
	}
});
