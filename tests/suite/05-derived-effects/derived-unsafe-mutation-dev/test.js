import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.unsafe-mutation'],
	description: 'In development mode, writing to a property of a state proxy created outside the derived, during its evaluation by a block created after a click, throws state_unsafe_mutation (ported from runtime-runes/side-effect-derived-object). Not in server mode: the block is created after a click, which only happens on the client',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { dev: true },
	runtimeError: 'state_unsafe_mutation',
	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
