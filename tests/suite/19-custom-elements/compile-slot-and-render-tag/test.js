import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.slot-and-render-tag'],
	description: 'A custom element component may contain both slot elements and render tags',
	kind: 'compile',
	compileOptions: { customElement: true },
	warnings: []
});
