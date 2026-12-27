import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.hoisted', 'svelte-head.server.order'],
	description: 'The head content of a component comes before the svelte:head content of a component that is rendered inside it. The hydration of such content is the subject of head-nested-hydrate',
	kind: 'runtime',
	modes: ['client', 'server'],
	head: '<meta name="spec-a"><meta name="spec-o"><meta name="spec-b"><meta name="spec-n">',

	test({ document, assert }) {
		const names = [...document.head.querySelectorAll('meta[name^="spec-"]')].map((m) => m.name);
		assert.deepEqual(names, ['spec-a', 'spec-o', 'spec-b', 'spec-n']);
	}
});
