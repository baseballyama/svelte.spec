import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.error.boundary', 'reactivity.error.derived-boundary'],
	description: 'The exception of a derived created and read in the first run of a user effect goes to the error boundary, and the read returns undefined (effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync }) {
		flushSync();
		assert.deepEqual(logs, [undefined]);
		assert.htmlEqual(target.innerHTML, '<p>boom</p>');
	}
});
