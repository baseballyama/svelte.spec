import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.lifecycle.destroy', 'ce.lifecycle.deferred'],
	description: 'A host removed by an if block loses its instance; the host created when the block is shown again gets a new instance with fresh state (no server mode: hosted instances exist only on the client)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ assert, target, flushSync }) {
		await Promise.resolve();
		const first = target.querySelector('ce-t-template-if-item');
		first.shadowRoot.querySelector('button').click();
		flushSync();
		assert.equal(first.shadowRoot.textContent, '1');
		target.querySelector('.toggle').click();
		flushSync();
		await Promise.resolve();
		assert.equal(first.shadowRoot.innerHTML, '');
		target.querySelector('.toggle').click();
		flushSync();
		const second = target.querySelector('ce-t-template-if-item');
		assert.notEqual(second, first);
		assert.equal(second.shadowRoot.innerHTML, '');
		await Promise.resolve();
		assert.equal(second.shadowRoot.textContent, '0');
	}
});
