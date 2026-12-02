import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'A binding restricted to details is rejected on svelte:element whatever its tag',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
