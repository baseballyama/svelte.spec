import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.role.tokens', 'a11y.role.effective'],
	description: 'ASCII upper-case letters in role are lowercased and the first known role is used',
	kind: 'compile',
	warnings: []
});
