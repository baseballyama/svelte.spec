import { defineTest } from '#harness';

// the classes of the elements after #ref, sorted, without the scoping classes (the classes of the scoped, class-less #ref element)
const classes = (root) => {
	const scoping = new Set(root.querySelector('#ref').classList);
	return [...root.querySelectorAll('#ref ~ *, #ref ~ div span')].map((el) =>
		[...el.classList].filter((c) => !scoping.has(c)).sort().join(' ')
	);
};
const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ['class.set', 'class.precedence', 'class.update'],
	description: 'On scoped and unscoped elements, class: directives combine with the class attribute (a falsy directive removes a name of the attribute) and update as their conditions change',
	kind: 'runtime',
	test({ target, assert, flushSync }) {
		assert.deepEqual(classes(target), ['bar', 'bar football', '', 'bar not-foo']);
		const [foo, bar] = target.querySelectorAll('button');
		foo.click();
		flushSync();
		assert.deepEqual(classes(target), ['bar foo', 'bar foo football', '', 'bar foo']);
		bar.click();
		flushSync();
		assert.deepEqual(classes(target), ['foo', 'foo football', '', 'foo']);
	},
	testServer({ html, assert }) {
		assert.deepEqual(classes(parse(html)), ['bar', 'bar football', '', 'bar not-foo']);
	}
});
