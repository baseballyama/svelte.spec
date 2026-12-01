import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.static.textarea"],
	description: "A textarea may have both a value attribute and children",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
