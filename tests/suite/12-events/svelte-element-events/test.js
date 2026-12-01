import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.svelte-element"],
	description: "Event attributes of svelte:element follow spread semantics: click is delegated, capture and other types use listeners on the element",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, window }) {
		assert.deepEqual(logs, ['evaluated']);
		const p = target.querySelector('p');
		p.click();
		p.dispatchEvent(new window.Event('ping', { bubbles: true }));
		assert.deepEqual(logs, ['evaluated', 'capture', 'native click', 'click', 'ping', 'native ping']);
	}
});
