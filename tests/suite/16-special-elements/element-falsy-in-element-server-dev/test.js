import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.falsy'],
	description: 'A svelte:element with a nullish tag inside another element renders nothing on the server in development mode, and does not throw',
	kind: 'ssr',
	compileOptions: { dev: true },
	html: '<div></div><svg></svg>'
});
