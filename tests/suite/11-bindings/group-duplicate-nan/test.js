import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.no-duplicates', 'bind.group.checkbox', 'bind.group.value-identity'],
	description: 'Duplicates in the array assigned by a checkbox group are removed with SameValueZero: two NaN values count once, and 0 and -0 count once',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const inputs = [...target.querySelectorAll('input')];
		const [output] = target.querySelectorAll('output');
		inputs[0].checked = true;
		inputs[1].checked = true;
		inputs[1].dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, '1 NaN');
		assert.deepEqual(inputs.map((i) => i.checked), [true, true, false, false]);
		inputs[2].checked = true;
		inputs[3].checked = true;
		inputs[3].dispatchEvent(new window.Event('change'));
		flushSync();
		assert.equal(output.textContent, '2 NaN,0');
	}
});
