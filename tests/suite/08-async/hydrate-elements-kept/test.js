import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.hydrate.resolved'],
	description: 'Hydration keeps the server-rendered elements whose attributes, text or each items depend on async expressions, and updates them in place afterwards',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const div = target.querySelector('#a');
		const items = [...target.querySelectorAll('i')];
		await tick();
		await tick();
		assert.equal(target.querySelector('#a'), div);
		assert.deepEqual([...target.querySelectorAll('i')], items);

		target.querySelector('button').click();
		await tick();
		assert.equal(target.querySelector('#a'), div);
		assert.htmlEqual(div.outerHTML, '<div id="a" title="t2"><span>2</span></div>');
	}
});
