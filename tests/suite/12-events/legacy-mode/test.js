import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.reevaluated', 'event.attach.delegated', 'event.attach.direct'],
	description:
		'Event attributes work in legacy mode; a reassigned top-level let is reactive state there, so the handler identifier is read when the event is dispatched',
	kind: 'runtime',
	compileOptions: { runes: false },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync, window }) {
		const p = target.querySelector('p');
		target.querySelector('#delegated').click();
		p.dispatchEvent(new window.Event('ping'));
		target.querySelector('#swap').click();
		flushSync();
		target.querySelector('#delegated').click();
		p.dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, ['a', 'a', 'b', 'b']);
	}
});
