import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.dev.console-log'],
	description:
		'In development mode, console.log with a state proxy argument warns console_log_state and still makes the original call with the original arguments (the proxy itself); whether a snapshot is also logged is not checked (Annex E; client and hydrate only: the server emits no such warning)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['console_log_state'],

	test({ target, assert, flushSync, logs, instance }) {
		target.querySelector('button').click();
		flushSync();
		const data = instance.get();
		// an additional log of a snapshot (Annex E) may also start with 'x', so only look for the original call
		const original = logs.filter(
			(entry) => Array.isArray(entry) && entry.length === 2 && entry[0] === 'x' && entry[1] === data
		);
		assert.equal(original.length, 1);
	}
});
