import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attr.quoted'],
	description: 'Legacy mode: a quoted value consisting of exactly one expression is an event attribute, for a delegated and a non-delegated type',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>0</button><p></p>',
	test({ target, assert, logs, flushSync, window }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		target.querySelector('p').dispatchEvent(new window.Event('ping'));
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><p></p>');
		assert.deepEqual(logs, ['ping']);
	}
});
