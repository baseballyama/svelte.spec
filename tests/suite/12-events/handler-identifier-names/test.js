import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.handler.function'],
	description: 'A handler function reads the component variables it names, whatever their names (_, __, event, e) (ported from runtime-runes/event-without-params-clash)',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, window }) {
		target.querySelector('button').click();
		target.querySelector('p').dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, [['underscore', 'dollars', 'event', 'e'], ['ping', 'e', 'event']]);
	}
});
