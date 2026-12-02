import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.call', 'use.update', 'use.destroy'],
	description: 'In dev mode an action is called on mount, update is called on change and destroy after removal, as in production mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>inc</button><button>hide</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		const [inc, hide] = target.querySelectorAll('button');
		assert.deepEqual(logs, [['called', 'DIV', 0]]);
		inc.click();
		flushSync();
		hide.click();
		flushSync();
		assert.deepEqual(logs, [['called', 'DIV', 0], ['update', 1], ['destroy', false]]);
	}
});
