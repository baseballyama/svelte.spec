import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.server.renders-nothing'],
	description: 'On the server, a component that uses a custom renderer contributes nothing to the head: neither its styles (with css injected) nor the svelte:head content of a DOM component rendered inside it (server only: on the client the DOM component is rendered across a crossing)',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { css: 'injected', experimental: { customRenderer: true } },
	html: '<p>before</p>',
	head: ''
});
