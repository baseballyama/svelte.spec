import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.profile.experimental-async'],
	description: 'With experimental.async, await is accepted in a template expression',
	kind: 'runtime',
	compileOptions: { runes: true, experimental: { async: true } },
	ssrHtml: '<p>done</p>',
	async test({ target, assert, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<p>done</p>');
	}
});
