import { defineTest } from '#harness';

export default defineTest({
spec: ["source.ts.raw-text"],
	description: "A <script lang=\"ts\"> text inside a JavaScript string literal enables TypeScript for the whole component",
	kind: 'compile',
	warnings: []
});
