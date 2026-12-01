import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.live'],
	description: 'Props whose expressions read state are live: the child sees the new value without being instantiated again',
	kind: 'runtime',
	html: '<button>inc</button><p>0</p><p>0</p><p>0!</p><p>0</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>1</p><p>10</p><p>1!</p><p>1</p>');
		assert.deepEqual(logs, ['init', 'init', 'init', 'init']);
	}
});
