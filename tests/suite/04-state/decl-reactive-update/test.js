import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.decl.read", "state.decl.write"],
	description: "Assigning a state variable updates the template and re-runs effects that read it",
	kind: 'runtime',
	html: '<button>0</button><button>0</button>',

	test({ target, assert, flushSync, logs }) {
		const [a, b] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['count 0']);

		a.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>0</button>');
		assert.deepEqual(logs, ['count 0', 'count 1']);

		b.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button><button>1</button>');
		assert.deepEqual(logs, ['count 0', 'count 1']);
	}
});
