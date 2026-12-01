import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attach.timing","event.managed.pointer-timing"],
	description: "Listeners for pointer, touch and wheel types receive events dispatched after mount and a flush",
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, window }) {
		const div = target.querySelector('div');
		for (const type of ['pointerenter', 'wheel', 'touchcancel', 'pointerdown']) {
			div.dispatchEvent(new window.Event(type, { bubbles: true }));
		}
		assert.deepEqual(logs, ['pointerenter', 'wheel', 'touchcancel', 'pointerdowncapture']);
	}
});
