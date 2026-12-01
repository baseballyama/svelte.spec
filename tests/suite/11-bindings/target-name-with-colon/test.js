import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.target.unknown-name'],
	description: 'Text after a second colon is part of the binding name',
	kind: 'compile-error',
	error: { code: 'bind_invalid_name' }
});
