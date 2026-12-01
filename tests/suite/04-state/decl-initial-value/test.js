import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.initial-value", "state.decl.read", "state.server.value"],
	description: "A state variable holds its initial argument, or undefined without one",
	kind: 'runtime',
	html: '<p>5 undefined raw undefined</p>'
});
