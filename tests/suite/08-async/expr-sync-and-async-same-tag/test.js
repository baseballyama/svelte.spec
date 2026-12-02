import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.expr.value', 'async.pending.initial'],
	description: 'A synchronous call and an awaited call in the same text are rendered together when the await resolves',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	compileOptions: { experimental: { async: true } },
	html: '<p>pending</p>',

	async test({ assert, target, tick }) {
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>foo bar</p>');
	}
});
