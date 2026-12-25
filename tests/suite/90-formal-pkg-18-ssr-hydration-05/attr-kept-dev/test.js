import { defineTest } from '#harness';
import { runTest } from '../_lib/run.js';

export default defineTest({
	spec: ['hydrate.attribute.repair', 'attr.runtime.hydration-src'],
	description: "In development mode, src, srcset and the href of a link keep the server value, with one hydration_attribute_changed for each that differs, and the other attributes of these elements get the client value, also with a spread attribute (hydrate only: hydrates with values that differ from the server render)",
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	runtimeWarnings: [
		'hydration_attribute_changed',
		'hydration_attribute_changed',
		'hydration_attribute_changed',
		'hydration_attribute_changed'
	],
	test: (ctx) =>
		runTest(ctx, { method: 'hydrate', cut: 0, sets: [] }, {
			server: [['root', null]],
			scripts: [['root', null]],
			ran: [],
			warnings: [
				'hydration_attribute_changed',
				'hydration_attribute_changed',
				'hydration_attribute_changed',
				'hydration_attribute_changed'
			],
			dom: [
				{
					el: 'img',
					old: 0,
					attrs: { alt: '', src: 'https://a.test/server', title: 'client' },
					kids: []
				},
				{
					el: 'img',
					old: 1,
					attrs: { alt: '', src: 'https://a.test/same', srcset: 'https://a.test/server 1x' },
					kids: []
				},
				{
					el: 'img',
					old: 2,
					attrs: { alt: '', src: 'https://a.test/server', title: 'client' },
					kids: []
				},
				{
					el: 'div',
					old: 3,
					attrs: {},
					kids: [
						{ el: 'link', old: 4, attrs: { href: 'https://a.test/server', rel: 'x' }, kids: [] },
						{ el: 'a', old: 5, attrs: { href: 'https://a.test/client' }, kids: [] }
					]
				}
			],
			after: []
		})
});
