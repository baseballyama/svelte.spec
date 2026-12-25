import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.render.props-default'],
	description:
		'A props option that is null or undefined is treated as absent: the props take their fallback values, in a synchronous read and when the result is awaited',
	kind: 'runtime',
	modes: ['server'],

	async testServer({ module, assert }) {
		for (const props of [null, undefined]) {
			assert.htmlEqual(render_body(module, props), '<p>fallback []</p>');
			assert.htmlEqual((await module.result({ props })).body, '<p>fallback []</p>');
		}

		function render_body(module, props) {
			return module.result({ props }).body;
		}
	}
});
