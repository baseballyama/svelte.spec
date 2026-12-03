import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.value.unquoted', 'attr.syntax.name'],
	description: 'An unquoted value ends before `<` and before a backtick; the code point starts the name of the next attribute (a boolean attribute here)',
	kind: 'runtime',
	html: '<div a="x" <y="" b="z" `w=""></div>',
	test: ({ target, assert }) => {
		const div = /** @type {HTMLDivElement} */ (target.querySelector('div'));
		assert.equal(div.getAttribute('a'), 'x');
		assert.equal(div.getAttribute('b'), 'z');
		assert.equal(div.getAttribute('<y'), '');
		assert.equal(div.getAttribute('`w'), '');
	}
});
