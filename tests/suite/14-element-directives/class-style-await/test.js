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
	spec: ['class.truthy', 'class.spread', 'style.set', 'style.spread'],
	description: 'With experimental.async, inside a boundary with a pending snippet, the condition of a class: directive and the value of a style: directive may await, with and without spread attributes; the pending snippet is shown first (the server renders the pending snippet)',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: 'loading',
	async test({ assert, target, tick }) {
		await tick();
		const divs = [...target.querySelectorAll('div')];
		assert.deepEqual(divs.map((d) => d.textContent), ['one', 'two', 'red', 'blue']);
		assert.deepEqual(divs.map((d) => [...d.classList].sort().join(' ')), ['one', 'two', '', '']);
		assert.deepEqual(styles(target, 'div'), [[], [], ['color: red'], ['color: blue']]);
	}
});
