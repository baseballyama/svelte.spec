import { defineTest } from '#harness';

export default defineTest({
	spec: ['lifecycle.ondestroy.server'],
	description: "During server rendering, the onDestroy callbacks of components whose content was discarded because an error boundary rendered its failed snippet are called too (server only: about server rendering)",
	kind: 'runtime',
	modes: ['server'],

	testServer({ module, assert, logs }) {
		const body = module.run();
		assert.htmlEqual(body, '<i>failed</i><p>outside</p>');
		assert.deepEqual(logs.filter((entry) => entry.startsWith('create')), ['create sibling', 'create thrower', 'create outside']);
		assert.deepEqual(logs.filter((entry) => entry.startsWith('destroy')).sort(), ['destroy outside', 'destroy sibling', 'destroy thrower']);
	}
});
