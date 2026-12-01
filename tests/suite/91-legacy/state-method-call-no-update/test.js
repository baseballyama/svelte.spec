import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.state.method-call', 'legacy.state.self-assignment'],
	description: 'Mutating an array with a method does not invalidate it; a later self-assignment does',
	kind: 'runtime',
	html: '<button>push</button><button>assign</button><p>1,2</p>',
	test({ target, assert, flushSync }) {
		const [push, assign] = target.querySelectorAll('button');
		push.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>push</button><button>assign</button><p>1,2</p>');
		assign.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>push</button><button>assign</button><p>1,2,3</p>');
	}
});
