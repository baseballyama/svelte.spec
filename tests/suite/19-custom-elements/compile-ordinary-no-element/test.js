import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.no-element'],
	description: 'A component compiled without the customElement option has no element property',
	kind: 'runtime',
	modes: ['client'],

	test({ assert, instance }) {
		assert.equal(instance.element, undefined);
	}
});
