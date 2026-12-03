import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.invalid-default'],
	description: 'The children prop that results from a let: directive throws invalid_default_snippet also when the child renames it (ported from runtime-runes/snippet-slot-let-renamed-children-error)',
	kind: 'runtime',
	compileOptions: { dev: true },
	runtimeError: 'invalid_default_snippet'
});
