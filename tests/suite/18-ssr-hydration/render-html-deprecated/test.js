import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.html-deprecated'],
	description: 'In async mode, reading html on the awaited render result throws html_deprecated',
	kind: 'runtime',
	modes: ['server'],
	compileOptions: { experimental: { async: true } },
	runtimeError: 'html_deprecated',
	async testServer({ module }) {
		await module.read_html();
	}
});
