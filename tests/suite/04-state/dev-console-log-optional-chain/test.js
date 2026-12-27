import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.dev.console-log'],
	description: 'A console call in an optional chain, console?.log(p) or console.log?.(p), emits console_log_state (development mode, client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	level: 'diagnostic',
	runtimeWarnings: ['console_log_state', 'console_log_state'],

	test({ target, assert, warnings }) {
		const [a, b] = target.querySelectorAll('button');
		a.click();
		assert.equal(warnings.length, 1);
		b.click();
		assert.equal(warnings.length, 2);
	}
});
