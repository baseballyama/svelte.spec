import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.catch.render', 'svelte-boundary.catch.update'],
	description: 'An exception thrown by a const tag directly inside a boundary, when the content is created or updated, is handled by the boundary (production mode; client only: the server has no transformError)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { dev: false },
	html: '<p>BOOM</p><div>OK</div><button>break</button>',
	test({ target, flushSync, assert }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<p>BOOM</p><p>BOOM</p><button>break</button>');
	}
});
