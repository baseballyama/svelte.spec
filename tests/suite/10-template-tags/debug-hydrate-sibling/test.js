import { defineTest } from '#harness';

export default defineTest({
	spec: ['debug.log', 'debug.rerun', 'debug.server'],
	description: 'A debug tag inside an element does not disturb the hydration of the following nodes and keeps logging after hydration (ported from hydration/no-reset-debug)',
	kind: 'runtime',
	html: '<div><span>something 42</span><button>inc</button></div>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div><span>something 43</span><button>inc</button></div>');
		assert.deepEqual(logs, [{ test: 42 }, { test: 43 }]);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, [{ test: 42 }]);
	}
});
