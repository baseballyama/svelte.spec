import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.void.no-content"],
	description: "`!DOCTYPE` (any case) is a void element name",
	kind: "compile",
	warnings: []
});
