import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.key.update"],
	description: "When a spread object is recomputed, an attachment key with the same value is not re-run, a new value replaces the attachment, and a falsy or missing value removes it",
	kind: 'runtime',
	html: '<button>next</button><div title="t0"></div>',
	test({ target, assert, logs, flushSync }) {
		const button = target.querySelector('button');
		assert.deepEqual(logs, ['attach stable', 'attach first']);
		button.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['attach stable', 'attach first', 'cleanup first', 'attach second']);
		button.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['cleanup second']);
		button.click();
		flushSync();
		assert.deepEqual(logs.splice(0), ['cleanup stable']);
		assert.htmlEqual(target.innerHTML, '<button>next</button><div title="t3"></div>');
	}
});
