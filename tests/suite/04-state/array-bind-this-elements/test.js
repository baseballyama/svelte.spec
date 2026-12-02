import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.length"],
	description: "bind:this into indices of an empty array state proxy extends its length, and readers of length update (port of runtime-runes/proxy-array-length; client and hydrate only: bind:this is not set on the server)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<input><input><input><div>3</div>'
});
