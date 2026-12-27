import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.hydration-src', 'attr.runtime.hydration-src-warning'],
	description: 'A src that differs from the server output and cannot be parsed as a URL is not applied during hydration and gives a dev warning (expected failure: the reference throws, reports hydration_mismatch and mounts the component again)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_attribute_changed'],
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('img').getAttribute('src'), 'a.png');
	}
});
