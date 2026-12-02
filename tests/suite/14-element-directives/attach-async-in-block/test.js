import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.call', 'attach.hydrate'],
	description: 'With experimental.async, an attachment on an element inside a block whose condition awaits is called once the block is rendered (client and hydrate: server rendering does not run it)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<div>attachment ran</div>');
	}
});
