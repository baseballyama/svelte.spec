import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.module.state-export-ok","source.module.default-export"],
	description: "export default of a $state binding that is never reassigned (near miss)",
	kind: 'compile',
	warnings: []
});
