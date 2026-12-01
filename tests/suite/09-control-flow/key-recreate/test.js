import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.initial', 'key.change', 'key.server'],
	description: 'Content is rendered once; when the key changes the old content is destroyed and new content (including components) is created; other changes update in place',
	kind: 'runtime',
	html: '<button>key</button><button>other</button><output><span>1:1</span></output>',

	test({ target, assert, flushSync, logs }) {
		const [key, other] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const span = output.querySelector('span');
		assert.deepEqual(logs, ['mount 1']);

		other.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>1:2</span>');
		assert.equal(output.querySelector('span'), span);
		assert.deepEqual(logs, ['mount 1']);

		key.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>3:3</span>');
		assert.notEqual(output.querySelector('span'), span);
		assert.deepEqual(logs, ['mount 1', 'destroy 1', 'mount 3']);
	}
});
