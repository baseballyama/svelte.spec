import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.unsafe-mutation.derived"],
	description: "Assigning outer state inside a derived throws state_unsafe_mutation (client only: the server does not track reactions)",
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'state_unsafe_mutation'
});
