import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.dev.console-log'],
	description:
		'console.error, console.trace and console.warn with a state proxy argument each warn console_log_state in development mode (client and hydrate only: the server emits no such warning; console.trace is replaced during the test to keep the output quiet, which does not change the console call)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['console_log_state', 'console_log_state', 'console_log_state'],

	test({ target, flushSync }) {
		const trace = console.trace;
		console.trace = () => {};
		try {
			target.querySelector('button').click();
			flushSync();
		} finally {
			console.trace = trace;
		}
	}
});
