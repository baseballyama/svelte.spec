import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.ts.lang-attribute","source.ts.comment"],
	description: "An HTML comment before <script lang=\"ts\"> does not stop the search: the script start tag after it decides [TS]",
	kind: 'compile',
	warnings: []
});
