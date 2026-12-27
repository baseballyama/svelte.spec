import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.hydration-src', 'attr.runtime.hydration-src-warning'],
	description: 'A srcset that differs from the server output, on an element without a srcset property, is not applied during hydration and gives a dev warning (expected failure: the reference throws and mounts the component again)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_attribute_changed'],
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('p').getAttribute('srcset'), 'a.png');
	}
});
