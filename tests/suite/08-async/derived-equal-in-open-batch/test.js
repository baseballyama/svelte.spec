import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.derived.equal'],
	description: 'When an async derived resolves to the value that an open batch in the view already gave it, an expression that depends only on the derived is not evaluated again (client only: about updates)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	async test({ target, assert, logs }) {
		const settle = () => new Promise((fulfil) => setTimeout(fulfil, 5));
		const resolve = async (key, value) => {
			globalThis.__requests[key](value);
			await settle();
		};
		await settle();
		await resolve('a:0', 7);
		await resolve('b:7', 'x');
		await resolve('c:0', 'y');
		assert.equal(target.querySelector('p').textContent, 'x y');
		const button = target.querySelector('button');
		button.click();
		await settle();
		await resolve('a:1', 11);
		assert.deepEqual(logs.filter((l) => l.startsWith('b')), ['b:7', 'b:11']);
		button.click();
		await settle();
		await resolve('a:2', 11);
		assert.deepEqual(logs.filter((l) => l.startsWith('b')), ['b:7', 'b:11']);
		await resolve('b:11', 'z');
		await resolve('c:1', 'u');
		await resolve('c:2', 'v');
		assert.equal(target.querySelector('p').textContent, 'z v');
		delete globalThis.__requests;
	}
});
