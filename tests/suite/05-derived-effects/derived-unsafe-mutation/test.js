import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.unsafe-mutation"],
	description: "Writing to a source that was not created during the evaluation of a derived throws state_unsafe_mutation in the client runtime. Not in server mode: the server does not check writes during the evaluation of a derived, so the server render succeeds and the error is raised when the client mounts or hydrates",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'state_unsafe_mutation'
});
