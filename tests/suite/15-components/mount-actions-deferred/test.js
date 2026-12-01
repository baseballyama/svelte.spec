import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.mount.effects-deferred'],
	description: 'mount runs the instance script synchronously but runs actions and attachments only at the next flush (no server mode: the behavior is exercised by client code run from an event handler)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>go</button><div></div>',

	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['script', 'after mount', 'action', 'attach', 'after flushSync']);
	}
});
