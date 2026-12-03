import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.fork.reverted', 'async.fork.discard'],
	description: 'A synchronous derived that a fork makes depend on other state (by changing a condition it reads) still depends, outside the fork, on the state it read before; after the fork is discarded, a real update of that state updates the derived (ported from the reference sample fork-derived-dependency-rollback; client only: forks do not exist on the server)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, flushSync }) {
		const [fork, , increment1] = target.querySelectorAll('button');
		const [p] = target.querySelectorAll('p');
		assert.equal(p.textContent, '0');

		fork.click();
		flushSync();
		assert.equal(p.textContent, '0');

		increment1.click();
		flushSync();
		assert.equal(p.textContent, '1');
	}
});
