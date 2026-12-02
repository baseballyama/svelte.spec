import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.call', 'attach.cleanup'],
	description: 'With experimental.async, an attachment in a component whose script awaits is applied once the component has rendered; its cleanup runs when the component is removed, and the attachment is applied again when the component is created again',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	async test({ assert, target, tick, logs }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>foo</p><div>foo</div>');
		assert.deepEqual(logs, ['attach']);
		const [toggle] = target.querySelectorAll('button');
		toggle.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button>');
		assert.deepEqual(logs, ['attach', ['cleanup', false]]);
		toggle.click();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>foo</p><div>foo</div>');
		assert.deepEqual(logs, ['attach', ['cleanup', false], 'attach']);
	}
});
