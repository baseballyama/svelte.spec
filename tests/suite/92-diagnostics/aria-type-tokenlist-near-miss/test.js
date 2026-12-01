import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.aria-type.tokenlist'],
	description: 'Tokens are lowercased and separated by runs of white space',
	kind: 'compile',
	warnings: []
});
