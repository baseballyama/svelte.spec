import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.shadowing'],
	description: 'A snippet block inside a component element may not have the name of a bind: directive of that element',
	kind: 'compile-error',
	error: { code: 'snippet_shadowing_prop' }
});
