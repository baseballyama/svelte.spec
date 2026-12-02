import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.function'],
	description: 'Production mode: an async arrow function and an async function expression used as handlers stay async functions: the code after await runs in a later microtask, without error (ported from runtime-runes/event-handler-async-delegated)',
	kind: 'runtime',
	compileOptions: { runes: true, dev: false },
	html: '<button>0</button><p></p>',
	async test({ target, assert, logs, flushSync, window }) {
		target.querySelector('button').click();
		target.querySelector('p').dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, [['before', 'click']]);
		await Promise.resolve();
		await Promise.resolve();
		flushSync();
		assert.deepEqual(logs, [['before', 'click'], 'after', ['ping after await', 'P']]);
		assert.htmlEqual(target.innerHTML, '<button>1</button><p></p>');
	}
});
