import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.conflict'],
	description: 'A text node that consists of U+00A0 after a children snippet block is content, and conflicts with the block',
	kind: 'compile-error',
	error: { code: 'snippet_conflict' }
});
