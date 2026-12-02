import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.component.set', 'bind.runtime.member'],
	description: 'A component prop bound to an accessor property of an object held by a const tag assigns through the setter (from the Svelte test bind-state-property)',
	kind: 'runtime',
	html: '<input type="checkbox" /><output>false</output>',

	test({ target, assert, flushSync }) {
		target.querySelector('input').click();
		flushSync();
		assert.equal(target.querySelector('output').textContent, 'true');
	}
});
