import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.hydration-src', 'attr.runtime.hydration-src-warning'],
	description: 'Without dev mode, a differing src is kept during hydration and no warning is emitted',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: [],
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('img')?.getAttribute('src'), 'https://example.com/server.png');
	}
});
