import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.destroyed'],
	description: 'When a component is destroyed while its instance script is suspended and the awaited promise later rejects, the rejection is not reported: no failed snippet and no uncaught error',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>hide</button><button>reject</button><i>loading</i>',

	async test({ assert, target, tick, logs }) {
		const [hide, reject] = target.querySelectorAll('button');

		hide.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>reject</button>');

		reject.click();
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>reject</button>');
		assert.deepEqual(logs, ['before']);
	}
});
