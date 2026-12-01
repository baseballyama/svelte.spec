import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.props-reactive'],
	description: 'When a slot prop changes, the slot content that uses it is updated',
	kind: 'runtime',
	html: '<button>inc</button><p>0 0</p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>1 2</p>');
	}
});
