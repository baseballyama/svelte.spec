import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.reset-onerror'],
	description: 'Calling reset synchronously in onerror throws svelte_boundary_reset_onerror; the content is not recreated',
	kind: 'runtime',
	html: '<p>0</p><button>inc</button>',
	test({ target, flushSync, assert }) {
		target.querySelector('button').click();
		assert.throws(() => flushSync(), (error) => /svelte_boundary_reset_onerror/.test(error.message));
		assert.htmlEqual(target.innerHTML, '<button>inc</button>');
	}
});
