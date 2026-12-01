import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.conflict"],
	description: "An explicit children snippet together with implicit children content is rejected",
	kind: "compile-error",
	error: {"code":"snippet_conflict"}
});
