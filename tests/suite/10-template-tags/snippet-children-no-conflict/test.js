import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.props.conflict"],
	description: "White space, comments and other snippets do not conflict with an explicit children snippet; regular elements are not affected",
	kind: "compile",
	warnings: []
});
