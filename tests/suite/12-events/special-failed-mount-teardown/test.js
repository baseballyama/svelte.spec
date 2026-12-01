import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.special.failed-mount-teardown'],
	description: 'When mount throws because a component rendered by Outer throws during instantiation, the listeners added by the svelte:window, svelte:document and svelte:body event attributes of Outer are removed. Client and hydrate only: the nested mount happens in an effect.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync, document, window }) {
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, 'caught boom');
		document.body.dispatchEvent(new window.Event('ping', { bubbles: true }));
		assert.deepEqual(logs, []);
	}
});
