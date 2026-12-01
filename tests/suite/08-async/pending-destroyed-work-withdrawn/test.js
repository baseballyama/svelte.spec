import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.pending.destroyed-work'],
	description: 'Destroying the effect of a pending run withdraws its pending work at once: the boundary reveals its content and runs its deferred effects although the promise never settles (client and hydrate: the server renders the pending snippet)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<button>hide</button><p>pending</p>',

	async test({ assert, target, tick, logs }) {
		await tick();
		assert.deepEqual(logs, []);

		target.querySelector('button').click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>hide</button><p>sibling</p>');
		assert.deepEqual(logs, ['effect ran']);
	}
});
