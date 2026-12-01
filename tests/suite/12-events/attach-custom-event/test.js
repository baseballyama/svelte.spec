import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attach.custom-event"],
	description: "Event attributes listen to custom event types, including CustomEvent with detail",
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, flushSync, window }) {
		target.querySelector('div').dispatchEvent(new window.CustomEvent('message-received', { detail: 'hi' }));
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, 'hi');
	}
});
