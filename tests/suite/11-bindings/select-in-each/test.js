import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.single', 'bind.select.change-event', 'bind.server.select'],
	description: 'Bound selects inside an each block select and assign the member of their own item (from the Svelte test select-bind-in-array)',
	kind: 'runtime',
	ssrHtml: '<select><option value="a" selected>a</option><option value="b">b</option></select><select><option value="a">a</option><option value="b" selected>b</option></select><output>a,b</output>',

	test({ target, assert, flushSync }) {
		const [s1, s2] = target.querySelectorAll('select');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual([s1.value, s2.value], ['a', 'b']);
		s1.value = 'b';
		s1.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'b,b');
	}
});
