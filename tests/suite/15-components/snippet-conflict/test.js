import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.conflict'],
	description: 'A children snippet block cannot be combined with other non-whitespace content of the component element',
	kind: 'compile-error',
	error: { code: 'snippet_conflict' }
});
