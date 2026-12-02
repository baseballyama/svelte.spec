import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.unsafe-mutation'],
	description: 'In development mode, writing to a property of a state proxy created outside the derived, during its evaluation by a block created after a click, throws state_unsafe_mutation (client only: the error is thrown by the flush; ported from runtime-runes/side-effect-derived-object)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'state_unsafe_mutation',
	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
