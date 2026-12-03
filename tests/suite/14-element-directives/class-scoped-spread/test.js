import { defineTest } from '#harness';

const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};
// the classes of el other than the given ones
const others = (el, ...known) => [...el.classList].filter((c) => !known.includes(c));

export default defineTest({
	spec: ['class.set', 'class.spread', 'class.update', 'class.server'],
	description: 'On an element with spread attributes and scoped styles, the class set is the scoping class plus the spread class plus the class: directives, on mount and after the directive or the spread class changes',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const [toggle, change] = target.querySelectorAll('button');
		const div = target.querySelector('div');
		assert.ok(div.classList.contains('foo') && div.classList.contains('bar'));
		const scoping = others(div, 'foo', 'bar');
		assert.equal(scoping.length, 1);
		toggle.click();
		flushSync();
		assert.deepEqual([...div.classList].sort(), ['foo', ...scoping].sort());
		change.click();
		flushSync();
		assert.deepEqual([...div.classList].sort(), ['baz', ...scoping].sort());
		toggle.click();
		flushSync();
		assert.deepEqual([...div.classList].sort(), ['bar', 'baz', ...scoping].sort());
	},
	testServer({ html, assert }) {
		const div = parse(html).querySelector('div');
		assert.ok(div.classList.contains('foo') && div.classList.contains('bar'));
		assert.equal(others(div, 'foo', 'bar').length, 1);
	}
});
