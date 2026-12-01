import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.name.invalid"],
	description: "Names with `-`, `.`, `_`, digits after the first code point and non-ASCII code points are accepted",
	kind: "compile",
	warnings: []
});
