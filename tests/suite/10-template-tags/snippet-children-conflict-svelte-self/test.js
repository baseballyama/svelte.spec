import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.conflict"],
	description: "snippet_conflict also applies to svelte:self",
	kind: 'compile-error',
	error: { code: 'snippet_conflict' }
});
