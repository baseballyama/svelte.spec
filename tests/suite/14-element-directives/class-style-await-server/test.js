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
	const divs = [...root.querySelectorAll('div')];
	assert.equal(divs.length, 4);
	assert.deepEqual(divs.map((d) => [...d.classList].sort().join(' ')), ['test', 'test2', '', '']);
	assert.deepEqual(styles(root, 'div'), [[], [], ['color: green'], ['color: blue']]);
};

export default defineTest({
	spec: ['class.server', 'class.truthy', 'style.server', 'style.set'],
	description: 'With experimental.async, server rendering awaits the condition of a class: directive and the value of a style: directive, with and without spread attributes, and the client renders the same once they resolve',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick }) {
		await tick();
		check(assert, target);
	},
	testServer({ html, assert }) {
		check(assert, parse(html));
	}
});
