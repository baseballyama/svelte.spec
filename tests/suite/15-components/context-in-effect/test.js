import { defineTest } from '#harness';

export default defineTest({
	spec: ['context.in-reaction'],
	description: 'getContext may be called in deriveds and effects of a component, including when they re-run after initialization',
	kind: 'runtime',
	html: '<button>v 0</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>v 1</button>');
		assert.deepEqual(logs, [['effect', 'v', 0], ['effect', 'v', 1]]);
	}
});
