import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.raw-text.content"],
	description: "A nested style element ends only at the exact lowercase `</style>`; `{` and `</STYLE>` are raw text",
	kind: "compile",
	warnings: []
});
