import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.conflict"],
	description: "A no-break space is not white space: content consisting of &nbsp; and a children snippet is rejected",
	kind: "compile-error",
	error: {"code":"snippet_conflict"}
});
