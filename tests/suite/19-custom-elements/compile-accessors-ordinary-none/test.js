import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.compile.accessors'],
	description: 'A runes-mode component that is not a custom element component has no prop accessors on the object returned by mount or hydrate (near miss of the custom element accessors)',
	kind: 'runtime',
	html: '<p>1</p>',

	test({ assert, instance }) {
		assert.equal(Object.getOwnPropertyDescriptor(instance, 'a'), undefined);
	}
});
