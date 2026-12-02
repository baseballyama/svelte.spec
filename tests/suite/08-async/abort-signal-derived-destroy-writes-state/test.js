import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.destroy', 'async.abort.effect'],
	description: 'The signal of a synchronous derived is aborted when the component that owns it is destroyed, and the abort listener can write state without error',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	html: '<p>0</p><button>increment</button> 0',

	test({ assert, target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>1</p><button>increment</button>');
	}
});
