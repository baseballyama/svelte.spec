import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.syntax"],
	description: "A type annotation is accepted with lang=\"ts\"",
	kind: "compile",
	warnings: []
});
