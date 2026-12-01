import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.conflict"],
	description: "A declaration tag counts as implicit children content for snippet_conflict",
	kind: "compile-error",
	error: {"code":"snippet_conflict"}
});
