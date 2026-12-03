import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.element.destroy', 'markup.element.script'],
	description: 'Nested script elements at the end, as the only node and at the start of a block branch are removed with the branch, and created again with it',
	kind: 'runtime',
	html: '<button>toggle</button> <div><p>a</p><script>void 0</script><script>void 1</script><script>void 2</script><p>b</p></div>',
	test: ({ target, assert, flushSync }) => {
		const button = /** @type {HTMLButtonElement} */ (target.querySelector('button'));
		const div = /** @type {HTMLDivElement} */ (target.querySelector('div'));
		button.click();
		flushSync();
		assert.htmlEqual(div.innerHTML, '');
		assert.equal(div.querySelectorAll('script').length, 0);
		button.click();
		flushSync();
		assert.htmlEqual(div.innerHTML, '<p>a</p><script>void 0</script><script>void 1</script><script>void 2</script><p>b</p>');
		button.click();
		flushSync();
		assert.equal(div.querySelectorAll('script').length, 0);
	}
});
