import { defineTest } from '#harness';

export default defineTest({
spec: ['options.combine.element-wins', 'options.preserve-whitespace'],
	description: '<svelte:options preserveWhitespace={false} /> takes precedence over the compile option',
	kind: 'runtime',
	compileOptions: { preserveWhitespace: true },

	test({ target, assert }) {
		assert.notEqual(target.querySelector('div').textContent, '   a\n\n   b   ');
	}
});
