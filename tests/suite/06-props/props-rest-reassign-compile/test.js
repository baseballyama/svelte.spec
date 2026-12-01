import { defineTest } from '#harness';

export default defineTest({
	spec: ["props.rest.reassign"],
	description: "Assigning the rest binding and the identifier-form binding compiles without error or warning",
	kind: 'compile',
	warnings: []
});
