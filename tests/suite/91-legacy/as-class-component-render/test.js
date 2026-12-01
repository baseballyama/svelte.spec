import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.render'],
	description: 'On the server, a class returned by asClassComponent has a render method that uses the context option and returns html, head and an empty css record, also through then()',
	kind: 'runtime',
	modes: ['server'],
	async testServer({ module, assert }) {
		const result = module.Ctor.render({ n: 3 }, { context: new Map([['k', 'ctx']]) });
		assert.htmlEqual(result.html, '<p>3 ctx</p>');
		assert.htmlEqual(result.head, '<title>t3</title>');
		assert.deepEqual(result.css, { code: '', map: null });
		const awaited = await result;
		assert.htmlEqual(awaited.html, '<p>3 ctx</p>');
		assert.htmlEqual(awaited.head, '<title>t3</title>');
		assert.deepEqual(awaited.css, { code: '', map: null });
	}
});
