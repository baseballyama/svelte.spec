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
	assert.deepEqual([...root.querySelectorAll('p')].map((p) => p.id), ['', 'b']);
	assert.deepEqual(styles(root, 'p'), [['color: red'], ['color: red']]);
};

export default defineTest({
	spec: ['style.shorthand', 'style.server'],
	description: 'A shorthand style: directive whose name is a derived uses the value of the derived, with and without a spread attribute (expected failure in server mode: the reference serializes the getter function of the derived)',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert }) {
		check(assert, target);
	},
	testServer({ html, assert }) {
		check(assert, parse(html));
	}
});
