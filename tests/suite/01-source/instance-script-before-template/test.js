import { defineTest } from '#harness';

export default defineTest({
spec: ['source.instance-script.per-instance'],
	description: 'The statements of the instance script run, in order, before the template is rendered',
	kind: 'runtime',
	html: '<p>a</p>',

	test({ assert, logs }) {
		assert.deepEqual(logs, ['script', 'script end', 'template']);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['script', 'script end', 'template']);
	}
});
