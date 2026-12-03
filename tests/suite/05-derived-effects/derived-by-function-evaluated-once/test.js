import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.destructure', 'derived.lazy'],
	description: 'The argument of $derived.by is evaluated once, when the declaration is evaluated, not at each evaluation of the derived; a destructured variable reads a getter of the returned object (ported from runtime-runes/derived-fn-destructure)',
	kind: 'runtime',
	html: '<button>0</button>',
	test({ assert, target, logs, flushSync }) {
		assert.deepEqual(logs, ['create_derived']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>4</button>');
		assert.deepEqual(logs, ['create_derived']);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['create_derived']);
	}
});
