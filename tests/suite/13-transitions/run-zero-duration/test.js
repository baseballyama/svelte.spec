import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.run.zero', 'transition.run.tick'],
	description: 'A transition without delay and duration starts and finishes within the flush; css is not called for the intro and is called with (0, 1) for the outro',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['introstart', 'tick 1 0', 'introend']);

		logs.length = 0;
		toggle.click();
		flushSync();
		assert.deepEqual(logs, ['outrostart', 'css 0 1', 'tick 0 1', 'outroend']);
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
	}
});
