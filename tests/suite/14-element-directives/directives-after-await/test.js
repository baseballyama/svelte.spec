import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.call", "attach.call", "attach.component.spread", "async.script.suspend"],
	description: "With experimental.async, actions and attachments whose expressions use bindings declared after a top-level await run once, with the value set after the await, on a connected element (client and hydrate: server rendering does not run them)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	async test({ assert, logs, tick, target }) {
		await new Promise((r) => setTimeout(r, 10));
		await tick();
		assert.htmlEqual(target.innerHTML, '<div></div><p></p><i></i>');
		assert.deepEqual(logs, [
			['action', 'DIV', 'ready', true],
			['attach', 'P', 'ready', true],
			['attach', 'I', 'child-ready', true]
		]);
	}
});
