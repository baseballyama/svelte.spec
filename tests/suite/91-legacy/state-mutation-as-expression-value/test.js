import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.mutation'],
	description: 'A mutation of legacy state used as an expression yields the value of the assignment or update expression (LegacyMutate step 4) and invalidates the binding (ported from runtime-legacy/invalidation-in-if-condition)',
	kind: 'runtime',
	html: '<button>false 0</button>',
	test({ target, assert, flushSync, logs }) {
		const b = target.querySelector('button');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>true 1</button>');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>false 1</button>');
		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>true 2</button>');
		assert.deepEqual(logs, [[5, 5, 7], [5, 5, 7], [5, 5, 7]]);
	}
});
