import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.same', 'component.props.live'],
	description: 'Props of a dynamic component update in place while the component value is unchanged',
	kind: 'runtime',
	html: '<button>inc</button><p>A1</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><p>A2</p>');
		assert.deepEqual(logs, ['mount A']);
	}
});
