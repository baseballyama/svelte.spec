import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-noop'],
	description:
		'In production mode, a second call of the same reset function only emits svelte_boundary_reset_noop: the content created by the first call is not created again and stays in place (client only: server rendering throws without transformError)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: false },
	html: '<p>failed</p><button>reset twice</button>',
	runtimeWarnings: ['svelte_boundary_reset_noop'],
	test({ target, flushSync, logs, assert }) {
		assert.deepEqual(logs, ['render']);
		const button = target.querySelector('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>ok</p><button>reset twice</button>');
		assert.deepEqual(logs, ['render', 'render']);
		const p = target.querySelector('p');
		flushSync();
		assert.equal(target.querySelector('p'), p);
	}
});
