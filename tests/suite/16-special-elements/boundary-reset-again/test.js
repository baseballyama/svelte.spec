import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-again'],
	description: 'If the content fails again after reset, the boundary handles the new error with a new reset function (client only)',
	kind: 'runtime',
	modes: ['client'],
	html: '<p>failed: attempt 1</p><button>retry</button><button>fix</button>',
	test({ target, flushSync, logs, assert }) {
		const [retry, fix] = target.querySelectorAll('button');
		retry.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>failed: attempt 2</p><button>retry</button><button>fix</button>');
		fix.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>ok</p><button>retry</button><button>fix</button>');
		assert.deepEqual(logs, ['attempt 1', 'attempt 2']);
	}
});
