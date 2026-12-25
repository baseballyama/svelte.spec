import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.server', 'attr.server.serialize'],
	description: 'An option whose value is undefined is not selected when its select has no value (expected to fail in server and hydrate mode on the reference, which compares the undefined value of the option with the missing value of the select)',
	kind: 'runtime',
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('select').selectedIndex, 0);
	},
	testServer: ({ html, assert }) => {
		assert.doesNotMatch(html, /selected/);
	}
});
