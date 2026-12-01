import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.attach.direct"],
	description: "Non-delegated types and capture-suffixed names are handled by listeners on the element itself",
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, logs, window }) {
		const p = target.querySelector('p');
		p.dispatchEvent(new window.Event('ping', { bubbles: true }));
		p.click();
		assert.deepEqual(logs, ['onping', 'native ancestor ping', 'onclickcapture', 'native ancestor click']);
	}
});
