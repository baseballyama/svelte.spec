import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.replay.attributes-removed', 'attr.runtime.hydration-src'],
	description: 'After hydration, a load/error element has the attributes that client rendering gives it, except a src whose server-rendered value differs, which is kept (hydrate only: the server and client values differ)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: [],

	test({ target, assert }) {
		const img = target.querySelector('img');
		assert.deepEqual([...img.attributes].map((a) => `${a.name}=${a.value}`).sort(), ['alt=', 'src=https://example.com/server.png', 'title=client']);
	}
});
