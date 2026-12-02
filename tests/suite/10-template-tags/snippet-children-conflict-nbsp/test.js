import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.conflict"],
	description: "Content consisting of &nbsp; (U+00A0 is not white space) next to a children snippet is a snippet_conflict",
	kind: "compile-error",
	error: {"code":"snippet_conflict"}
});
