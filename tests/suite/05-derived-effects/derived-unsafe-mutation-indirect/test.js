import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.unsafe-mutation"],
	description: "state_unsafe_mutation is also thrown when the write happens in a function called by the derived, and when the derived is read outside any effect",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	runtimeError: 'state_unsafe_mutation',
	test({ target }) {
		target.querySelector('button').click();
	}
});
