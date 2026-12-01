import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.initial-run'],
	description: 'Reactive statements run once after the rest of the instance script, in order, before the template is evaluated',
	kind: 'runtime',
	html: '<p>1</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['script 1', 'script 2', ['first', 1], ['second', 1], 'template']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['script 1', 'script 2', ['first', 1], ['second', 1], 'template']);
	}
});
