import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.unsafe-mutation"],
	description: "Writing a property of a state proxy that was not created during the evaluation of a derived throws state_unsafe_mutation (production mode, client only)",
	kind: "runtime",
	modes: ["client"],
	runtimeError: "state_unsafe_mutation"
});
