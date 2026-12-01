import { defineTest } from '#harness';

export default defineTest({
spec: ['source.trailing-whitespace'],
	description: 'An empty source text is a component with an empty template',
	kind: 'runtime',
	html: ''
});
