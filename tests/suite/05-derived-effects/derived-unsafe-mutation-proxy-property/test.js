import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.unsafe-mutation"],
	description: "Writing a property of a state proxy that was not created during the evaluation of a derived throws state_unsafe_mutation (production mode). Not in server mode: the server does not check writes during the evaluation of a derived, so the server render succeeds and the error is raised when the client mounts or hydrates",
	kind: "runtime",
	modes: ["client", "hydrate"],
	runtimeError: "state_unsafe_mutation"
});
