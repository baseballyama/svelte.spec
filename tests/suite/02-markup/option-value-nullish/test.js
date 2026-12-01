import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.option.value'],
	description: 'An undefined or null option value, plain or spread, sets the value to the empty String (client and hydrate: the server omits the attribute)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test: ({ target, assert }) => {
		assert.deepEqual([...target.querySelectorAll('option')].map((o) => o.value), ['', '', '']);
	}
});
