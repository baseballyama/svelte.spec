import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.await"],
	description: "An await expression inside a nested function of an attachment expression is allowed",
	kind: 'compile',
	compileOptions: { experimental: { async: true } },
	warnings: []
});
