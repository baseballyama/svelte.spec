import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.unsafe-mutation'],
	description: 'Assigning state from inside an $inspect callback throws state_unsafe_mutation (no server mode: the error happens on interaction)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'state_unsafe_mutation',

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
