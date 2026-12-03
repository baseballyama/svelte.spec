import { defineTest } from '#harness';

export default defineTest({
	spec: ["mode.store-candidate"],
	description: "A store binding declared in the module script makes $state a store subscription in the instance script and template",
	kind: 'compile',
	warnings: []
});
