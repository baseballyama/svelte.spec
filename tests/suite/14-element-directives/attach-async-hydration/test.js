import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.hydrate', 'attach.falsy', 'attach.component.update', 'attach.component.spread', 'attach.component.unused'],
	description: 'With experimental.async and a top-level await, hydrating a component with an attach tag whose expression is initially undefined keeps the server-rendered content; the attachment is not applied by a component that does not spread its props, and a component that spreads them applies it to its element once the expression becomes a function (after bind:this) (hydrate mode only)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick, logs }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<div><div>foo</div><div>bar</div></div>');
		assert.deepEqual(logs, [['attached', 'bar']]);
	}
});
