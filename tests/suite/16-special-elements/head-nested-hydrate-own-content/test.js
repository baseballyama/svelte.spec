import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.hydrate'],
	description:
		'A component inside svelte:head with a svelte:head and other content of its own: hydration claims the server-rendered nodes of both and leaves no second copy',
	kind: 'runtime',
	html: '<p>x</p>',

	test({ assert, document }) {
		const names = [...document.head.querySelectorAll('meta')].map((m) => m.name).sort();
		assert.deepEqual(names, ['inner', 'mid']);
	}
});
