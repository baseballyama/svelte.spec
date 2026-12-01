import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.update.absent"],
	description: "update is not called when the directive has no value, nor when update is absent or falsy when the action returns",
	kind: 'runtime',
	html: '<button>inc</button><div>0</div><div></div><div></div>',
	ssrHtml: '<button>inc</button><div></div><div></div><div></div>',
	async test({ target, assert, logs, flushSync }) {
		await Promise.resolve();
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, []);
	}
});
