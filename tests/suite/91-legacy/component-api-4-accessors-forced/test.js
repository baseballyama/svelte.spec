import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.v4.accessors', 'legacy.accessors.option'],
	description: 'With compatibility.componentApi 4 the component has accessors even when svelte:options sets accessors={false}',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { compatibility: { componentApi: 4 } },
	html: '<p>1</p>',
	test({ assert, instance, target }) {
		assert.equal(instance.value, 1);
		instance.value = 2;
		assert.htmlEqual(target.innerHTML, '<p>2</p>');
	}
});
