import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.run-recursive'],
	description: 'When a re-run of the function of run writes state that it read, the runtime warning legacy_recursive_reactive_block is emitted and the function is not run again because of that write',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: true },
	html: '<button>0</button>',
	runtimeWarnings: ['legacy_recursive_reactive_block'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>2</button>');
		assert.deepEqual(logs, [['run', 0], ['run', 1]]);
	}
});
