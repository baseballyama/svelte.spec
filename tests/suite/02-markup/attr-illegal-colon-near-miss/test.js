import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.warning.illegal-colon"],
	description: "`xmlns:`, `xlink:` and `xml:` prefixes do not warn",
	kind: "compile",
	warnings: []
});
