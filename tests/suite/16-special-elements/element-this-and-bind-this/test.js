import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-element.bind-this-ok"],
	description: "this and bind:this together are accepted",
	kind: 'compile',
	warnings: []
});
