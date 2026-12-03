import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.select.value-identity', 'bind.select.single'],
	description: 'Option values and the bound value are compared after replacing state proxies by their targets: a state proxy of an object matches the object itself, in both directions',
	kind: 'runtime',
	ssrHtml: '<select><option value="[object Object]">a</option><option value="[object Object]" selected>b</option></select><select><option value="[object Object]">a</option><option value="[object Object]" selected>b</option></select><output>b b</output>',

	test({ target, assert, flushSync }) {
		const [x, y] = target.querySelectorAll('select');
		const [output] = target.querySelectorAll('output');
		assert.equal(x.selectedIndex, 1);
		assert.equal(y.selectedIndex, 1);
		assert.equal(output.textContent, 'b b');

		x.selectedIndex = 0;
		x.dispatchEvent(new window.Event('change'));
		y.selectedIndex = 0;
		y.dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, 'a a');
		assert.equal(x.selectedIndex, 0);
		assert.equal(y.selectedIndex, 0);
	}
});
