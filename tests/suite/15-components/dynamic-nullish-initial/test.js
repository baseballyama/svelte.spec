import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.nullish', 'component.dynamic.server'],
	description: 'A dynamic component whose value is null renders nothing, on the server and on the client, until the value becomes a component',
	kind: 'runtime',
	html: '<button>set</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>set</button><p>A!</p>');
		assert.deepEqual(logs, ['mount A']);
	}
});
