import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.destroyed'],
	description: 'When a component is destroyed while its instance script is suspended at a top-level await, the remaining steps never run and no error is reported (client only: the server renders the pending snippet and never evaluates the content)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: '<button>hide</button><button>resolve</button><i>loading</i>',

	async test({ assert, target, tick, logs }) {
		const [hide, resolve] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['before']);

		hide.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>resolve</button>');

		resolve.click();
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>resolve</button>');
		assert.deepEqual(logs, ['before']);
	}
});
