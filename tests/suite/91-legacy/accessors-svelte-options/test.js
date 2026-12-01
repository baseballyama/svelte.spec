import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.accessors.option', 'legacy.accessors.svelte-options'],
	description: '<svelte:options accessors> enables accessors; accessors use the prop names, not the local names',
	kind: 'runtime',
	modes: ['client'],
	warnings: [],
	html: '<p>a</p>',
	test({ assert, instance, target }) {
		assert.equal(instance.value, 'a');
		instance.value = 'b';
		assert.htmlEqual(target.innerHTML, '<p>b</p>');
	}
});
