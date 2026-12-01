import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.restrict.allowed"],
	description: "bind: on components, use:, attachments, class:, style:, svelte:element, svelte:boundary and blocks are accepted",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
