import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.function'],
	description:
		'A function expression handler is created once, when the element is created: a property stored on the function by one call is seen by the next call, for a delegated (click) and a non-delegated (ping) type, also after a state change re-renders the element content',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>0</button><p></p>',
	test({ target, assert, logs, flushSync, window }) {
		const button = target.querySelector('button');
		const p = target.querySelector('p');
		button.click();
		flushSync();
		button.click();
		flushSync();
		p.dispatchEvent(new window.Event('ping'));
		p.dispatchEvent(new window.Event('ping'));
		assert.htmlEqual(button.innerHTML, '2');
		assert.deepEqual(logs, [
			['click', 1],
			['click', 2],
			['ping', 1],
			['ping', 2]
		]);
	}
});
