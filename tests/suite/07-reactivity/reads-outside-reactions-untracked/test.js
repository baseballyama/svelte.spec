import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.get.no-reaction', 'untrack.inv.untracked'],
	description: 'Reads made while no reaction is running (script top level, event handlers) record no dependency',
	kind: 'runtime',
	html: '<button>read</button><button>inc</button><p>0</p>',
	test({ target, assert, flushSync, logs }) {
		const [read, inc] = target.querySelectorAll('button');
		read.click();
		flushSync();
		inc.click();
		flushSync();
		assert.deepEqual(logs, ['effect', 'handler read 0', 'effect']);
		assert.htmlEqual(target.innerHTML, '<button>read</button><button>inc</button><p>0</p>');
	}
});
