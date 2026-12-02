import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.accessors.svelte-options'],
	description: 'svelte:options accessors={false} takes precedence over the accessors compile option: the instance exports object has no accessor for the prop',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { accessors: true },
	warnings: ['options_deprecated_accessors'],
	html: '<p>1</p>',
	test({ assert, instance }) {
		assert.equal('value' in instance, false);
	}
});
