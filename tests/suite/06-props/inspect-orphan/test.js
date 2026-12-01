import { defineTest } from '#harness';

export default defineTest({
	spec: ['inspect.orphan'],
	description: 'Executing $inspect outside component initialization and outside an effect throws effect_orphan in development mode (no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'effect_orphan',

	test({ target }) {
		target.querySelector('button').click();
	}
});
