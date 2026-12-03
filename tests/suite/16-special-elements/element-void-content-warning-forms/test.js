import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.void-content-warning', 'svelte-element.void'],
	description: 'dynamic_void_element_content is emitted for a void tag whose content is a component or a block, even if the block renders nothing; the content is not rendered',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<br><div>hello</div><input>',
	runtimeWarnings: ['dynamic_void_element_content', 'dynamic_void_element_content'],
	testServer({ warnings, assert, level }) {
		// Warning codes are not checked below the diagnostic level.
		if (level === 'language') return;
		assert.deepEqual(warnings, ['dynamic_void_element_content', 'dynamic_void_element_content']);
	}
});
