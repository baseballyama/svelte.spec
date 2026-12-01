import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.equality', 'each.keyed.reuse'],
	description: 'Object keys are compared by identity: an equal-looking but distinct object is a new key',
	kind: 'runtime',
	html: '<button>update</button><output><span>a</span><span>b</span></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const [a, b] = output.querySelectorAll('span');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>b</span><span>a</span><span>a</span>');
		const spans = [...output.querySelectorAll('span')];
		assert.deepEqual(spans.slice(0, 2), [b, a]);
		assert.ok(spans[2] !== a && spans[2] !== b);
	}
});
