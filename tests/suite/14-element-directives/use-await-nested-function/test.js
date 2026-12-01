import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.await"],
	description: "An await expression inside a function in the parameter expression of a use: directive is allowed",
	kind: 'compile',
	compileOptions: { experimental: { async: true } },
	warnings: []
});
