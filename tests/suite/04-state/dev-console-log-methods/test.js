import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.dev.console-log"],
	description: "console.info, debug, dir, group and groupCollapsed with a state proxy argument each warn console_log_state; groupCollapsed([data]) receives an array, not a proxy, and does not (development mode)",
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeWarnings: ['console_log_state', 'console_log_state', 'console_log_state', 'console_log_state'],

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
