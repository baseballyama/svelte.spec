import { defineTest } from '#harness';

export default defineTest({
	spec: ["event.delegate.outside-root"],
	description: "An element moved out of the mount target still runs its delegated handler",
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, document }) {
		const button = document.body.lastElementChild;
		assert.equal(button?.textContent, 'moved');
		button.click();
		flushSync();
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, '1');
	}
});
