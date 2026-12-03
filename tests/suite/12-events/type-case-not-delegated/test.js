import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.direct', 'event.attr.type', 'event.attr.case-sensitive'],
	description:
		'IsDelegatedEventType is case-sensitive: onClick, onCLICK and onInput listen to Click, CLICK and Input with a managed listener on the element, so non-bubbling events of those types (which never reach a delegation root) call them. Client and hydrate only: events are dispatched.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		const div = target.querySelector('div');
		div.dispatchEvent(new window.Event('Click'));
		div.dispatchEvent(new window.Event('CLICK'));
		div.dispatchEvent(new window.Event('Input'));
		div.dispatchEvent(new window.Event('click'));
		div.dispatchEvent(new window.Event('input'));
		assert.deepEqual(logs, ['Click', 'CLICK', 'Input']);
	}
});
