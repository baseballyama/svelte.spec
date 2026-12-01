import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.valid-elements'],
	description: 'Media bindings are only valid on audio and video',
	kind: 'compile-error',
	error: { code: 'bind_invalid_target' }
});
