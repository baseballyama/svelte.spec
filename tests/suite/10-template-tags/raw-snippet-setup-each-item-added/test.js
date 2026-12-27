import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.raw.setup'],
	description:
		'setup is called after the element has been inserted before the anchor, also in an item that an update adds to an each block and that has no other content',
	kind: 'runtime',
	html: '<p><i>1</i></p><button>add</button>',

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['1 true']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p><i>1</i><i>2</i></p><button>add</button>');
		assert.deepEqual(logs, ['1 true', '2 true']);
	}
});
