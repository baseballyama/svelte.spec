import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.hydrate'],
	description:
		'A component with a svelte:head inside the content of svelte:head, followed by other content: hydration claims the server-rendered nodes of both and leaves no second copy',
	kind: 'runtime',
	html: '<p>x</p>',

	test({ assert, document }) {
		const names = [...document.head.querySelectorAll('meta')].map((m) => m.name).sort();
		assert.deepEqual(names, ['after', 'inner']);
	}
});
