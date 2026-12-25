import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.syntax.expected-token'],
	description: 'Rejects an at-rule in a block that is followed by `}` instead of `;` or a block',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
