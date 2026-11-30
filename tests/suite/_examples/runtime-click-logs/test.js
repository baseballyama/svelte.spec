import { defineTest } from '#harness';

export default defineTest({
	spec: ['example.runtime'],
	description: 'Clicking a button updates state, the DOM, and re-runs an effect',
	kind: 'runtime',
	html: '<button>clicks: 0</button>',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['effect 0']);

		button.click();
		flushSync();

		assert.htmlEqual(target.innerHTML, '<button>clicks: 1</button>');
		assert.deepEqual(logs, ['effect 0', 'effect 1']);
	}
});
