import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.syntax"],
	description: "Const tags with identifier and destructuring patterns and a parenthesized sequence are accepted",
	kind: "compile",
	warnings: []
});
