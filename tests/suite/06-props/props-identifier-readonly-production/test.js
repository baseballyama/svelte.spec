import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.rest.readonly'],
	description: 'In production mode, assigning a property of the identifier-form props object fails with a TypeError in strict code and does not change it (no server mode: the test clicks a button)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<button>original</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [true, 'original']);
		assert.htmlEqual(target.innerHTML, '<button>original</button>');
	}
});
