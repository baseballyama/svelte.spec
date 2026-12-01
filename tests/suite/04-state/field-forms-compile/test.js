import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.forms"],
	description: "All forms of state field declarations are accepted",
	kind: 'compile',
	warnings: []
});
