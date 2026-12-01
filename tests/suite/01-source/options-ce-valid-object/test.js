import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.valid-object"],
	description: "A valid object with tag, props, shadow, extend and an unknown key",
	kind: 'compile',
	compileOptions: {"customElement":true},
	warnings: []
});
