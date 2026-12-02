import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.component.no-listener', 'event.component.prop'],
	description: 'Functions passed as on-prefixed props to a legacy-mode component that does not declare them and to a runes-mode component that keeps them in its rest props without using them are not called for the events of the elements they render (capture-suffixed and non-delegated names included)',
	kind: 'runtime',
	compileOptions: {},
	html: '<button class="legacy">l</button><button class="runes" title="r">onclick,onclickcapture</button>',
	test({ target, assert, logs, window }) {
		for (const b of target.querySelectorAll('button')) {
			b.click();
			b.dispatchEvent(new window.Event('ping', { bubbles: true }));
		}
		assert.deepEqual(logs, []);
	}
});
