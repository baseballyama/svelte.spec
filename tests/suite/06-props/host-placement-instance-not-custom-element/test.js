import { defineTest } from '#harness';

export default defineTest({
	spec: ['host.early.placement'],
	description: '$host() as a statement of the instance script of a component that is not a custom element is rejected (ported from compiler-errors/runes-wrong-host-placement)',
	kind: 'compile-error',
	error: { code: 'host_invalid_placement' }
});
