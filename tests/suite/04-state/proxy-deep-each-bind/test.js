import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.get-deep", "state.proxy.set-notify"],
	description: "bind:checked on a property of an element of an array state proxy, inside an each block, updates readers of that property",
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('input');
		assert.equal(target.querySelector('p').textContent, 'b');
		a.checked = true;
		a.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(target.querySelector('p').textContent, 'a,b');
		b.checked = false;
		b.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(target.querySelector('p').textContent, 'a');
	}
});
