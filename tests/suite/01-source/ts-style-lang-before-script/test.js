import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.lang-attribute"],
	description: "A lang attribute on a style element before <script lang=\"ts\"> does not match R; the script decides [TS]",
	kind: 'compile',
	warnings: []
});
