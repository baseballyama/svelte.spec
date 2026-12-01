import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.runes.other-labels'],
	description: 'A labelled statement in runes mode runs once and is not re-run when the state it reads changes',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>inc</button><output>false</output>',

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'true');
		assert.deepEqual(logs, ['label false']);
	}
});
