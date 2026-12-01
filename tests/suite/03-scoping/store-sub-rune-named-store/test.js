import { defineTest } from '#harness';

export default defineTest({
	spec: ["store.sub.rune-name-declared"],
	description: "$state is a store subscription when a top-level binding named state exists",
	kind: 'runtime',
	html: "<p>store value effect store</p>"
});
