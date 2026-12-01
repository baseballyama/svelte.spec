import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.intro.local', 'transition.outro.local'],
	description: 'Local transitions in a key block play when the key changes, not when the key block is created or removed with an enclosing block',
	kind: 'runtime',
	html: '<button>show</button><button>key</button>',

	test({ target, assert, flushSync, logs }) {
		const [show, key] = target.querySelectorAll('button');
		show.click();
		flushSync();
		assert.deepEqual(logs, []);
		key.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['0 out', '1 in']);
		logs.length = 0;
		show.click();
		flushSync();
		assert.deepEqual(logs, []);
	}
});
