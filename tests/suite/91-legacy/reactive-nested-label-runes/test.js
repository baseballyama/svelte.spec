import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.runes-invalid'],
	description: 'In runes mode a $: label that is not at the top level of the instance script is an ordinary labeled statement and is not an error',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>0</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['label']);
	}
});
