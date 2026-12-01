import { defineTest } from '#harness';
import { serialize, find, fire } from './renderer.js';

export default defineTest({
	spec: ['renderer.probe'],
	kind: 'runtime',
	compileOptions: { experimental: { customRenderer: true } },
	html: '<custom-root></custom-root>',
	test({ target, assert, flushSync, instance, mode }) {
		assert.equal(serialize(target), '<custom-root><box n="[number 0]">count: 0</box></custom-root>');
		fire(find(target, 'box'), 'click');
		flushSync();
		assert.equal(serialize(target), '<custom-root><box n="[number 1]">count: 1</box></custom-root>');
		instance.inc();
		flushSync();
		assert.equal(serialize(target), '<custom-root><box n="[number 2]">count: 2</box></custom-root>');
	},
	testServer({ html, assert }) { console.error(JSON.stringify(html)); }
});
