import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-noop'],
	description: 'A second call of the same reset function only warns (development mode; client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	runtimeWarnings: ['svelte_boundary_reset_noop'],
	test({ target, flushSync, assert }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>ok</p><button>reset twice</button>');
	}
});
