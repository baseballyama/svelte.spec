import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-destroyed'],
	description: 'Calling reset after the boundary was destroyed does nothing: the content is not created again (its expression is not evaluated) and no warning is emitted (client only)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<p>failed</p><button>hide</button><button>reset</button>',
	runtimeWarnings: [],
	test({ target, flushSync, logs, assert }) {
		const [hide, reset] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['render']);
		hide.click();
		flushSync();
		reset.click();
		flushSync();
		assert.deepEqual(logs, ['render']);
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>reset</button>');
	}
});
