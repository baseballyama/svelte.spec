import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.assignment', 'legacy.state.mutation', 'legacy.reactive.rerun', 'legacy.reactive.topological'],
	description: 'In development mode, legacy state, mutations and reactive statements behave as in production mode, without runtime warnings',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>0</button><button>0</button><p>0</p>',
	test({ target, assert, flushSync, logs }) {
		const [count, obj] = target.querySelectorAll('button');
		count.click();
		flushSync();
		obj.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button><p>2</p>');
		assert.deepEqual(logs, [['reactive', 0, 0], ['reactive', 2, 0], ['reactive', 2, 1]]);
	},
	testServer({ assert, logs }) {
		assert.deepEqual(logs, [['reactive', 0, 0]]);
	}
});
