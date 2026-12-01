import { defineTest } from '#harness';

export default defineTest({
spec: ["source.import.before-after-update"],
	description: "beforeUpdate may be imported in legacy mode",
	kind: 'compile',
	warnings: []
});
