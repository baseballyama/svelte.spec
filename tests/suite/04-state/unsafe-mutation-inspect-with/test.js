import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.eager"],
	description: "Writing state inside the callback of $inspect().with, which runs untracked in an eager effect, throws state_unsafe_mutation (development mode, client only)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'state_unsafe_mutation'
});
