import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.let-conflict'],
	description: 'let: on a component with an explicit children snippet is rejected',
	kind: 'compile-error',
	error: { code: 'let_directive_snippet_conflict' }
});
