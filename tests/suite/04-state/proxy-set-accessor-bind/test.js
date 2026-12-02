import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.set-accessor", "state.proxy.get-accessor"],
	description: "bind:value to an accessor property of a state proxy calls the getter and the setter with the proxy as this (port of runtime-runes/proxy-set-accessor)",
	kind: 'runtime',
	ssrHtml: '<input value="SVELTE"><p>svelte</p>',

	test({ target, assert, flushSync }) {
		const input = target.querySelector('input');
		assert.equal(input.value, 'SVELTE');
		input.value = 'SVELTEy';
		input.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(target.querySelector('p').textContent, 'sveltey');
		assert.equal(input.value, 'SVELTEY');
	}
});
