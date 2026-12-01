import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.array.methods"],
	description: "Mutating array methods update an each block that reads the array",
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const p = target.querySelector('p');
		const button = (name) => [...target.querySelectorAll('button')].find((b) => b.textContent === name);
		const steps = [
			['push', '3;1;2;4;'],
			['pop', '3;1;2;'],
			['shift', '1;2;'],
			['unshift', '9;1;2;'],
			['splice', '9;5;6;2;'],
			['sort', '2;5;6;9;'],
			['reverse', '9;6;5;2;'],
			['fill', '0;6;5;2;'],
			['copyWithin', '0;0;5;2;']
		];
		assert.equal(p.textContent, '3;1;2;');
		for (const [name, expected] of steps) {
			button(name).click();
			flushSync();
			assert.equal(p.textContent, expected, name);
		}
	}
});
