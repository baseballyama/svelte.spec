import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.wait', 'async.batch.atomic'],
	description: 'The content of a boundary that still shows its pending snippet does not show a value computed from a change of a batch that is not committed, also when the async expression requests an abort signal (expected failure: the reference shows b1 next to a paragraph that still shows 0)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, instance }) {
		const wait = async () => {
			for (let i = 0; i < 6; i++) await tick();
		};
		await wait();
		instance.settle('a0');
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>0 a0</p><i>pending</i>');

		instance.set(1);
		await wait();
		instance.settle('b0');
		await wait();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>0 a0</p>');
		assert.equal(target.querySelector('div')?.textContent ?? 'b0', 'b0');

		instance.settle('b1');
		await wait();
		assert.htmlEqual(target.querySelector('p').outerHTML, '<p>0 a0</p>');
		assert.equal(target.querySelector('div')?.textContent ?? 'b0', 'b0');

		instance.settle('a1');
		await wait();
		assert.htmlEqual(target.innerHTML, '<p>1 a1</p><div>b1</div>');
	}
});
