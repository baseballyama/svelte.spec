import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.script.suspend', 'async.script.effects-after-await', 'async.pending.initial'],
	description: 'A top-level await suspends the instance script; the rest of the script, including effect creation, runs after the promise resolves, and the template is shown only then (client only: the server renders the pending snippet)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },
	html: '<button>resolve</button><p>loading</p>',

	async test({ assert, target, tick, logs }) {
		const [resolve] = target.querySelectorAll('button');
		assert.deepEqual(logs, ['before']);

		resolve.click();
		await tick();
		assert.deepEqual(logs, ['before', 'after ready', 'effect 0']);
		assert.htmlEqual(
			target.innerHTML,
			'<button>resolve</button><h1>static</h1><button>ready 0</button>'
		);

		const [, button] = target.querySelectorAll('button');
		button.click();
		await tick();
		assert.htmlEqual(button.innerHTML, 'ready 1');
		assert.deepEqual(logs, ['before', 'after ready', 'effect 0', 'effect 1']);
	}
});
