import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.destroyed'],
	description: 'When the block containing a pending await expression is destroyed, its eventual result is ignored (client only: the server renders the pending snippet)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>hide</button><button>resolve</button><p>loading</p>',

	async test({ assert, target, tick }) {
		const [hide, resolve] = target.querySelectorAll('button');

		hide.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>resolve</button>');

		resolve.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><button>resolve</button>');
	}
});
