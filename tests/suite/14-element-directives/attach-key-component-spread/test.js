import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.key', 'attach.key.update', 'attach.key.server'],
	description: 'An attachment key spread onto a component as a prop and spread again by the component onto an element is applied to that element; replacing the object cleans up the old attachment and applies the new one',
	kind: 'runtime',
	html: '<button>update</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		assert.deepEqual(logs, ['one DIV']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['one DIV', 'cleanup one', 'two DIV']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
