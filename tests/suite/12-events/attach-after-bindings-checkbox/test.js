import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.attach.after-bindings'],
	description: 'onchange written before bind:checked runs after the binding has updated the state, on an element without and with a spread attribute; oninput on an element with a spread attribute runs after bind:value (ported from runtime-runes/event-attribute-after-binding)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync, window }) {
		const [output] = target.querySelectorAll('output');
		target.querySelector('.simple').click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'true true false false');
		target.querySelector('.rest').click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'true true true true');
		const text = target.querySelector('.text');
		text.value = 'a';
		text.dispatchEvent(new window.Event('input', { bubbles: true }));
		assert.deepEqual(logs, [['oninput', 'a']]);
	}
});
