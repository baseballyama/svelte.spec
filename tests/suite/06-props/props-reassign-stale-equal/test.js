import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.reassign.local'],
	description: 'A local assignment of a prop holds, also when the parent has just changed the value it passes and the assigned value equals the one that the prop had before',
	kind: 'runtime',
	html: '<button>1</button>',

	test({ target, assert, logs, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [1]);
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
	}
});
