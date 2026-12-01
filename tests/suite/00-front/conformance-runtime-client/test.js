import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.client', 'conformance.profile.hydration'],
	description: 'Mounting produces the DOM, and updates and effects happen in the specified order',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<button>0</button>',
	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		assert.deepEqual(logs, [['effect', 0]]);
		button.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>1</button>');
		assert.deepEqual(logs, [['effect', 0], ['effect', 1]]);
	}
});
