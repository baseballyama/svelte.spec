import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.instance.destroy'],
	description: 'When the fragment containing a component element is destroyed, the instance is destroyed: its DOM is removed and its teardowns run; other instances are unaffected',
	kind: 'runtime',
	html: '<button>hide</button><p>a</p><p>b</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><p>b</p>');
		assert.deepEqual(logs, ['a effect teardown', 'a destroy']);
	}
});
