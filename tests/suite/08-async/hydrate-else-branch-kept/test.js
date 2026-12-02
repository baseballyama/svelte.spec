import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.resolved', 'async.expr.untaken-branch'],
	description: 'Hydrating an if block whose condition awaits keeps the server-rendered element of the selected branch in the document',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const e = target.querySelector('#else-branch');
		assert.equal(e?.isConnected, true);
		await tick();
		await tick();
		assert.equal(e?.isConnected, true);
		assert.equal(target.querySelector('#else-branch'), e);
		assert.htmlEqual(target.innerHTML, '<p id="else-branch">else branch</p>');
	}
});
