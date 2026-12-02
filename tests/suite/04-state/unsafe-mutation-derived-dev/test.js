import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.derived"],
	description: "In development mode too, assigning outer state inside a derived read by the template throws state_unsafe_mutation (client only)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeError: 'state_unsafe_mutation'
});
