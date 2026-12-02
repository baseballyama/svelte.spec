import { defineTest } from '#harness';

const buttons = '<button>clear</button><button>shift</button>';

export default defineTest({
	spec: ['attach.cleanup', 'effect.teardown.values'],
	description: 'With experimental.async, when the write that destroys an attachment waits for async work, the cleanup runs once that work resolves and still reads the value from before the write (client mode only: the pending snippet is controlled by the test)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	async test({ assert, target, logs, tick }) {
		const [clear, shift] = target.querySelectorAll('button');
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${buttons}<p>1</p><div></div>`);
		clear.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${buttons}<p>1</p><div></div>`);
		assert.deepEqual(logs, []);
		shift.click();
		await tick();
		assert.htmlEqual(target.innerHTML, `${buttons}<p>none</p>`);
		assert.deepEqual(logs, ['detach: 1']);
	}
});
