import { defineTest } from '#harness';

export default defineTest({
	spec: ['hydrate.props-id'],
	description: 'Each hydrated instance gets the $props.id() value that the server produced for it, for nested and sibling instances (hydrate only: compares the server and client values)',
	kind: 'runtime',
	modes: ['hydrate'],
	test({ target, assert }) {
		const all = globalThis.__ssr18_ids;
		delete globalThis.__ssr18_ids;
		assert.equal(all.length, 8);
		const server = all.slice(0, 4);
		const client = all.slice(4);
		assert.equal(new Set(server).size, 4);
		assert.deepEqual(client, server);
		assert.deepEqual([...target.querySelectorAll('[id]')].map((e) => e.id), server);
	}
});
