import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.call', 'attach.tracking', 'attach.cleanup'],
	description: 'In dev mode an attachment is called on mount, re-run when state it read changes, and cleaned up after removal, as in production mode',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>inc</button><button>hide</button><div></div>',
	test({ target, assert, logs, flushSync }) {
		const [inc, hide] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		hide.click();
		flushSync();
		assert.deepEqual(logs, [['attach', 'DIV', 0], ['cleanup', true], ['attach', 'DIV', 1], ['cleanup', false]]);
	}
});
