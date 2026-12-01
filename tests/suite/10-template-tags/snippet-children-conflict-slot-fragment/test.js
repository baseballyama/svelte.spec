import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.conflict"],
	description: "A svelte:fragment with a slot attribute counts as content for snippet_conflict, although it is not implicit children content",
	kind: "compile-error",
	error: {"code":"snippet_conflict"}
});
