import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.interface.instance-export-value'],
	description: 'The property of an exported function declaration that the script reassigns reads the current value of the binding. Server mode is omitted because instance exports are not exposed there',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { runes: true },
	html: '<button>go</button>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['old', 'new']);
	}
});
