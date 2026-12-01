import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.content.set'],
	description: 'The client converts the bound value as value + "" does (ToPrimitive with no hint, so valueOf before toString). Client and hydrate only: the server converts with ToString ([[ref:bind.server.content]])',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert }) {
		const [div] = target.querySelectorAll('div');
		assert.equal(div.textContent, '1');
	}
});
