import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.erase.declarations"],
	description: "Near miss: declare global with only an interface is erased",
	kind: 'compile',
	warnings: []
});
