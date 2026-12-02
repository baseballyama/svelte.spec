import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.enable.non-suspending'],
	description: 'A top-level await of a .svelte.js module is an ordinary ECMAScript top-level await and needs no option',
	kind: 'compile',
	compileOptions: { experimental: { async: false } },
	warnings: []
});
