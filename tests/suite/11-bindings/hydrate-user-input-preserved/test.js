import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.hydrate.user-input', 'bind.hydrate.group'],
	description: 'During hydration, an input whose value or checkedness was changed after server rendering keeps it, and the binding takes the changed value; a radio group takes the value of the checked member by the next microtask (hydrate only: the change must happen between server rendering and hydration)',
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ target, assert, flushSync }) {
		await Promise.resolve();
		flushSync();
		const [text, box] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(text.value, 'typed');
		assert.equal(box.checked, true);
		assert.equal(output.textContent, 'typed true b');
	}
});
