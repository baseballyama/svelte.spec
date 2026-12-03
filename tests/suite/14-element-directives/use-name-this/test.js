import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.call', 'use.name.optional', 'use.name.computed'],
	description: 'For an action name with ?. or with a computed (non-identifier) part, the action is called with the object of the last property access as the this value',
	kind: 'runtime',
	html: '<p></p><p></p><p></p><p></p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [
			['optional', true],
			['optional chain', true],
			['computed', true],
			['computed nested', true]
		]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
