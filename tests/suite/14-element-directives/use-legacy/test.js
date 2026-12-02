import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.call', 'use.update', 'use.destroy', 'use.order.element'],
	description: 'In legacy mode actions are called on mount with the element (and the parameter), update is called when the parameter changes, and destroy after removal',
	kind: 'runtime',
	html: '<button>change</button><button>hide</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		const [change, hide] = target.querySelectorAll('button');
		assert.deepEqual(logs, [['called', 'DIV', 'one', true], ['plain', 1]]);
		change.click();
		flushSync();
		hide.click();
		flushSync();
		assert.deepEqual(logs, [['called', 'DIV', 'one', true], ['plain', 1], ['update', 'two'], ['destroy', false]]);
	}
});
