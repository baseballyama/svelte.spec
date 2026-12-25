import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.dev.assignment-value-stale'],
	description: 'An assignment whose value is used inside the setter of a bind: directive warns; only an assignment that is the whole body of the setter is exempt (inputs are not changed on the server)',
	runtimeWarnings: ['assignment_value_stale'],
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	test({ target, window, flushSync }) {
		const input = target.querySelector('input');
		input.value = 'a';
		input.dispatchEvent(new window.Event('input', { bubbles: true }));
		flushSync();
	}
});
