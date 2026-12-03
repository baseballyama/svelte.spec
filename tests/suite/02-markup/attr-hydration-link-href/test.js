import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.runtime.hydration-src', 'attr.runtime.hydration-src-warning'],
	description: 'During hydration, a differing href of a link element is kept and a dev warning is emitted, while the href of an a element is updated to the client value without a warning',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: ['hydration_attribute_changed'],
	test: ({ target, assert }) => {
		assert.equal(target.querySelector('link')?.getAttribute('href'), '/server.css');
		assert.equal(target.querySelector('a')?.getAttribute('href'), '/client.css');
	}
});
