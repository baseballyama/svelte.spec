import { defineTest } from '#harness';

const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

export default defineTest({
	spec: ['class.spread', 'attr.class.falsy-primitive'],
	description:
		'On an element with spread attributes and a scoping class, a class value 0 stays in the class list next to the scoping class',
	kind: 'runtime',
	test({ target, assert }) {
		const { classList } = target.querySelector('p');
		assert.ok(classList.contains('0'), classList.value);
		assert.equal(classList.length, 2);
	},
	testServer({ html, assert }) {
		const { classList } = parse(html).querySelector('p');
		assert.ok(classList.contains('0'), classList.value);
		assert.equal(classList.length, 2);
	}
});
