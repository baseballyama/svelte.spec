import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.render'],
	description: 'When the rendering fails, awaiting the object returned by the render method of a class returned by asClassComponent rejects with the exception (outside async mode)',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert }) {
		assert.htmlEqual((await module.Ctor.render({})).html, '<p>ok</p>');
		await assert.rejects(
			(async () => await module.Ctor.render({ fail: true }))(),
			(e) => e instanceof Error && e.message === 'failed'
		);
	}
});
