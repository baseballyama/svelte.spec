import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.effects-may-write', 'reactivity.set.unsafe-mutation.derived'],
	description: 'A template expression that contains a call is evaluated by a derived, so a write made while it is evaluated throws state_unsafe_mutation (client and hydrate: server rendering evaluates the expression without the reactivity machine, so the check does not apply there; hydration creates the same derived as a mount)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'state_unsafe_mutation'
});
