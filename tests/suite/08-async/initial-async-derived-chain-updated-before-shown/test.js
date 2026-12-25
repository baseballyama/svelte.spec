import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.batch.atomic', 'async.derived.value', 'async.derived.rerun', 'async.initial.root-waits'],
	description: 'Updates made before the root content is shown, with a chain of async deriveds whose first one requests an abort signal: the content is shown with the values computed from the state it shows (expected failure: the reference evaluates the await expression only with the old value of the async derived it reads and keeps showing that result, with no work pending)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, tick, instance }) {
		const wait = async () => {
			for (let i = 0; i < 6; i++) await tick();
		};
		const check = () => {
			const p = target.querySelector('p');
			if (p === null) return;
			const [a, b, sum] = p.textContent.split(' ').map(Number);
			assert.equal(sum, a + b, p.textContent);
		};
		await wait();
		instance.settle('x0');
		await wait();
		check();
		instance.set_a(1);
		await wait();
		check();
		instance.settle('y1');
		await wait();
		check();
		instance.set_b(2);
		await wait();
		check();
		instance.settle('x2');
		await wait();
		check();
		for (let i = 0; i < 20 && instance.settle_first() > 0; i++) {
			await wait();
			check();
		}
		assert.htmlEqual(target.innerHTML, '<p>1 2 3</p>');
	}
});
