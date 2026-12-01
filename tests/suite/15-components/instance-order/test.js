import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.instance.order', 'component.instance.effects-order'],
	description: 'A child instance is created synchronously at its position in the parent template; user effects of children run before those of the parent; server rendering runs the scripts in the same order and no effects',
	kind: 'runtime',
	html: '<span>before</span><p>a</p><span>between</span><p>b</p><span>after</span>',

	test({ assert, logs }) {
		assert.deepEqual(logs, [
			'parent script',
			'parent pre',
			'a script',
			'a pre',
			'a template',
			'b script',
			'b pre',
			'b template',
			'a effect',
			'b effect',
			'parent effect'
		]);
	},

	testServer({ assert, logs }) {
		assert.deepEqual(logs, ['parent script', 'a script', 'a template', 'b script', 'b template']);
	}
});
