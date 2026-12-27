import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.await.destroyed'],
	description:
		'When a branch is destroyed while one of its declaration tags is suspended, the declaration tags and const tags that follow are never evaluated (client only: the server renders the pending snippet)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: '<button>hide</button><button>resolve</button><i>loading</i>',

	async test({ target, assert, tick, logs }) {
		const [hide, resolve] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['before']);

		hide.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>resolve</button>');

		resolve.click();
		await tick();
		await new Promise((f) => setTimeout(f));
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>resolve</button>');
		assert.deepEqual(logs, ['before']);
	}
});
