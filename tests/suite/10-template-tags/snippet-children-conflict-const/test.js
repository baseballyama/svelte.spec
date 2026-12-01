import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.conflict"],
	description: "A const tag counts as implicit children content",
	kind: "compile-error",
	error: {"code":"snippet_conflict"}
});
