import { defineTest } from '#harness';

export default defineTest({
	spec: ['lib.reactivity.set.has-absent'],
	description: 'A derived that calls has for absent elements of a SvelteSet, and a derived of that derived, are recomputed each time one of those elements is added, until none is left (ported from runtime-runes/inspect-derived-4 without $inspect, whose console output is implementation-defined)',
	kind: 'runtime',
	html: '<button>see</button><output>0 [0,1,2]</output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '1 [1,2]');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '2 [2]');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, ' []');
		// adding undefined (the value of current when nothing is left) changes nothing that is read
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, ' []');
	}
});
