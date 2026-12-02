import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.cleanup', 'effect.teardown.values'],
	description: 'The cleanup of an attachment destroyed because state became null reads the value the state had before that write',
	kind: 'runtime',
	html: '<button>clear</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>clear</button>');
		assert.deepEqual(logs, ['detach: 1']);
	}
});
