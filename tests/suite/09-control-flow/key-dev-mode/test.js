import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.initial', 'key.change', 'key.same', 'key.server'],
	description: 'In development mode, the content of a key block is kept while the key is unchanged and recreated (with its components) when the key changes',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>key</button><button>other</button><output><span>1:1</span></output>',

	test({ target, assert, flushSync, logs }) {
		const [key, other] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const span = output.querySelector('span');

		other.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>1:2</span>');
		assert.equal(output.querySelector('span'), span);

		key.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<span>3:3</span>');
		assert.notEqual(output.querySelector('span'), span);
		assert.deepEqual(logs, ['mount 1', 'destroy 1', 'mount 3']);
	}
});
