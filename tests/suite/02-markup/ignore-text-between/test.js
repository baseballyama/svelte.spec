import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.text-between"],
	description: "Text and other comments between the comment and the node do not end its effect",
	kind: "compile",
	warnings: []
});
