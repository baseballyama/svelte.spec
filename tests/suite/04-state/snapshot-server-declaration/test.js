import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.snapshot.server-declaration"],
	description: "On the server, a snapshot that initializes a declaration is a copy (expected failure: the reference server compiler drops the rune)",
	kind: 'ssr',
	html: '<p>1 2</p>'
});
