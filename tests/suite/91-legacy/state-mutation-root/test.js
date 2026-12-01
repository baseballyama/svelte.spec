import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.mutation'],
	description: 'A member assignment invalidates the root variable, so every expression that reads it is updated',
	kind: 'runtime',
	html: '<button>inc</button><p>1</p><p>{"a":{"b":1}}</p>',
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>2</p><p>{"a":{"b":2}}</p>');
	}
});
