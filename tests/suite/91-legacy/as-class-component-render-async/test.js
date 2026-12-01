import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.render.async'],
	description: 'In async mode, the thenable returned by the render method of a class returned by asClassComponent waits for asynchronous rendering, fulfils with html, head, css and hashes, and rejects with the rendering error',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	async testServer({ module, assert }) {
		const result = await module.Ctor.render({}, { csp: { hash: true } });
		assert.htmlEqual(result.html, '<p>world 42</p>');
		assert.match(result.head, /<script/);
		assert.deepEqual(result.css, { code: '', map: null });
		assert.equal(result.hashes.script.length, 1);
		assert.match(result.hashes.script[0], /^sha256-/);
		await assert.rejects(
			Promise.resolve(module.Ctor.render({ fail: true })),
			(e) => e instanceof Error && e.message === 'rejected'
		);
	}
});
