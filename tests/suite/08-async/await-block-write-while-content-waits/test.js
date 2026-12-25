import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.commit', 'reactivity.inv.no-lost-updates'],
	description: 'State that a binding in the new content of an await block reads and that changes while the content waits for async work does not stop the content from being shown and updated',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const [gate, s, count, resolve] = target.querySelectorAll('button');
		const text = () => target.querySelector('p')?.textContent;

		gate.click();
		await tick();
		s.click();
		await tick();
		resolve.click();
		await tick();
		await tick();
		assert.equal(text(), 'second 0');
		assert.equal(target.querySelector('input').value, 'b');

		count.click();
		await tick();
		assert.equal(text(), 'second 1');
	}
});
