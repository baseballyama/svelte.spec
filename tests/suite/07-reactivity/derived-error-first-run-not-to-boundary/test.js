import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.derived-boundary'],
	description: 'An exception thrown by a derived whose owner effect has not completed its first run (a derived read at the top level of a component script inside an error boundary) propagates to the reader, which catches it; the boundary is not involved, both when the component is created with the boundary and when it is created later inside the mounted boundary',
	kind: 'runtime',
	html: '<p>child</p><button>show</button>',
	async test({ target, assert, flushSync, logs, tick }) {
		assert.deepEqual(logs, ['caught derived failed']);
		target.querySelector('button').click();
		flushSync();
		await tick();
		assert.deepEqual(logs, ['caught derived failed', 'caught derived failed']);
		assert.htmlEqual(target.innerHTML, '<p>child</p><p>child</p><button>show</button>');
	}
});
