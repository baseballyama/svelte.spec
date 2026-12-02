import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.new-content', 'async.batch.atomic'],
	description: 'The svelte:head content of a component created by an update is not applied while the update waits for async work of that component, and is applied together with it',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, document }) {
		const [toggle, resolve] = target.querySelectorAll('button');
		toggle.click();
		await tick();
		assert.equal(document.title, '');
		toggle.click();
		await tick();
		assert.equal(document.title, '');
		toggle.click();
		await tick();
		assert.equal(document.title, '');

		resolve.click();
		await tick();
		await tick();
		assert.equal(document.title, 'title');
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>resolve</button><p></p>');
	}
});
