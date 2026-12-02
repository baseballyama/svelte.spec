import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.other-case', 'event.svelte-element'],
	description: 'Attributes written on a svelte:element whose names start with another case of on and have more than two code points are neither handlers nor attributes on the client. Client only: whether server rendering serializes such an attribute written on a svelte:element (not from a spread) is implementation-defined (Annex E), so the hydrated element may keep it.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	html: '<div title="t"></div>',
	test({ target, assert, logs, window }) {
		const div = target.querySelector('div');
		div.click();
		div.dispatchEvent(new window.Event('Click'));
		div.dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, []);
	}
});
