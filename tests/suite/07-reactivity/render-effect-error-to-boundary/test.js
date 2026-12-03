import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-boundary'],
	description: 'An exception thrown by a template (render) effect when it re-runs is passed to the nearest error boundary',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>0</p><button>inc</button>',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['onerror render failed']);
		assert.htmlEqual(target.innerHTML, '<p>failed</p><button>inc</button>');
	}
});
