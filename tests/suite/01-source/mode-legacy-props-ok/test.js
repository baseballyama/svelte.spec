import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.runes.props-invalid", "mode.runes.rest-props-invalid"],
	description: "$$props and $$restProps are allowed in legacy mode (near miss)",
	kind: 'compile',
	warnings: []
});
