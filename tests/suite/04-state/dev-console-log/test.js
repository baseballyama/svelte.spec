import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.console-log"],
	description: "Logging a state proxy with console.log warns in development mode",
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: ['console_log_state'],

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
