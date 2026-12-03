import { defineTest } from '#harness';

const parse = (html) => {
	const template = document.createElement('template');
	template.innerHTML = html;
	return template.content;
};

// the text of the class attribute is implementation-defined (Annex E), so only the set of classes is compared
const check = (assert, root) => {
	const p = root.querySelector('p');
	assert.equal(p.textContent, 'a');
	assert.equal(p.id, 'a');
	assert.deepEqual([...p.classList].sort(), ['x']);
};

export default defineTest({
	spec: ['class.shorthand', 'class.server'],
	description: 'A shorthand class: directive whose name is a derived uses the value of the derived on an element with a spread attribute; the derived is false, so the class is absent (expected failure in server mode: the reference tests the getter function of the derived, which is truthy)',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ assert, target }) {
		check(assert, target);
	},
	testServer({ assert, html }) {
		check(assert, parse(html));
	}
});
