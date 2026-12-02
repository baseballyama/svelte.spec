import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.abort.destroy', 'async.abort.rerun', 'async.abort.effect'],
	description: 'When an effect throws on a rerun and its boundary destroys it, the signal of the failing run is aborted as well as the signal of the run it replaced',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>increment</button>',

	test({ assert, target, flushSync, logs }) {
		assert.deepEqual(logs.splice(0), ['run 0']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>failed</p>');
		assert.deepEqual(logs.splice(0), ['aborted 0', 'run 1', 'aborted 1']);
	}
});
