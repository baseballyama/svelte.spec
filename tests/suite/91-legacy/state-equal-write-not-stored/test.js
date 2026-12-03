import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.equality'],
	description: 'A write of -0 to a legacy state binding that holds 0 compares equal and is not stored: reading the binding yields +0. Not run in server mode, which cannot click',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>Infinity</button>',
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [Infinity]);
		assert.htmlEqual(target.innerHTML, '<button>Infinity</button>');
	}
});
