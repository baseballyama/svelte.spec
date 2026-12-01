import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.modifier.local', 'transition.modifier.global'],
	description: 'Unknown modifiers are ignored (the directive is local), and global wins when both local and global are given',
	kind: 'runtime',
	html: '<button>outer</button>',

	test({ target, assert, flushSync, logs }) {
		const [outer] = target.querySelectorAll('button');
		outer.click();
		flushSync();
		assert.deepEqual(logs, ['both']);
	}
});
