import { defineTest } from '#harness';

const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ['class.set', 'class.svelte-element', 'class.update', 'class.server'],
	description: 'class: directives on <svelte:element> combine with the scoping class and a static or expression class attribute, also on the new element created when the tag changes',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		const [active, tag] = target.querySelectorAll('button');
		const els = () => [...target.children].filter((el) => el.nodeName !== 'BUTTON');
		const [red, blue] = els();
		assert.ok(red.classList.contains('red') && blue.classList.contains('blue'));
		const scoping = [...red.classList].filter((c) => c !== 'red');
		assert.equal(scoping.length, 1);
		const expect = (names, base) => [base, ...scoping, ...names].sort();
		assert.deepEqual([...blue.classList].sort(), expect([], 'blue'));

		active.click();
		flushSync();
		assert.deepEqual(els().map((el) => [...el.classList].sort()), [expect(['active'], 'red'), expect(['active'], 'blue')]);

		tag.click();
		flushSync();
		assert.deepEqual(els().map((el) => el.nodeName), ['SPAN', 'SPAN']);
		assert.deepEqual(els().map((el) => [...el.classList].sort()), [expect(['active'], 'red'), expect(['active'], 'blue')]);

		active.click();
		flushSync();
		assert.deepEqual(els().map((el) => [...el.classList].sort()), [expect([], 'red'), expect([], 'blue')]);
	},
	testServer({ html, assert }) {
		const [red, blue] = parse(html).querySelectorAll('div');
		const scoping = [...red.classList].filter((c) => c !== 'red');
		assert.equal(scoping.length, 1);
		assert.deepEqual([...blue.classList].sort(), ['blue', ...scoping].sort());
	}
});
