import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.cdo-cdc"],
	description: "<!-- and --> are ignored between top-level rules",
	kind: 'compile',
	warnings: []
});
