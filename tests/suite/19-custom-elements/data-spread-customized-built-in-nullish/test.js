import { defineTest } from '#harness';

export default defineTest({
	spec: ['ce.data.is-attribute', 'ce.data.spread'],
	description: "When a spread property of a customized built-in element disappears or becomes undefined, null or undefined is assigned to the setter of the element (client only: custom element registry)",
	kind: 'runtime',
	modes: ['client'],

	async test({ target, assert, flushSync, logs }) {
		const el = target.querySelector('button');
		for (const input of target.querySelectorAll('input')) {
			input.click();
			flushSync();
		}
		assert.deepEqual(el.calls, [['foo', 1], ['foo', null], ['foo', 2], ['foo', undefined]]);
	}
});
