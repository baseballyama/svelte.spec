import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.spread.boolean-string', 'attr.server.boolean'],
	description: 'On an element with a spread attribute, the empty String makes a boolean attribute present, for a spread property and for an attribute of the element whose value is an expression evaluating to the empty String (which without a spread would make it absent, see attr-boolean-empty-string)',
	kind: 'runtime',
	html: '<input required=""><input disabled=""><input disabled="">',
	test: ({ target, assert }) => {
		const [a, b, c] = target.querySelectorAll('input');
		assert.equal(a.required, true);
		assert.equal(b.disabled, true);
		assert.equal(c.disabled, true);
	}
});
