import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.class.string', 'class.set'],
	description: "The constant class of a scoped element is applied on the client without escaping an ampersand in it (client and hydrate only: about the client)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert }) {
		const [span] = target.querySelectorAll('span');
		const [i] = target.querySelectorAll('i');
		assert.ok(span.classList.contains('[&>*]:a'), span.className);
		assert.ok(i.classList.contains('a&b'), i.className);
	}
});
