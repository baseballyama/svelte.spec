import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.error'],
	description: 'An exception thrown when the configuration of an outro is obtained is passed to the nearest boundary enclosing the construct that removes the content, not to a boundary that encloses only the target',
	kind: 'runtime',
	html: '<button>out</button><p></p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual(logs, ['outer out']);
		assert.htmlEqual(target.innerHTML, '<button>out</button><i>outer failed</i>');
	}
});
