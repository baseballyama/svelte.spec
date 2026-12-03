import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.value-identity', 'bind.group.radio'],
	description: 'Group values and the bound value are compared after replacing state proxies by their targets: a state proxy of an object matches the object itself, in both directions',
	kind: 'runtime',
	ssrHtml: '<input type="radio" class="x" value="[object Object]" /><input type="radio" class="x" value="[object Object]" checked /><input type="radio" class="y" value="[object Object]" /><input type="radio" class="y" value="[object Object]" checked /><output>b b</output>',

	test({ target, assert, flushSync }) {
		const x = target.querySelectorAll('input.x');
		const y = target.querySelectorAll('input.y');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual([...x].map((i) => i.checked), [false, true]);
		assert.deepEqual([...y].map((i) => i.checked), [false, true]);
		assert.equal(output.textContent, 'b b');

		x[0].click();
		y[0].click();
		flushSync();
		assert.equal(output.textContent, 'a a');
		assert.deepEqual([...x].map((i) => i.checked), [true, false]);
		assert.deepEqual([...y].map((i) => i.checked), [true, false]);
	}
});
