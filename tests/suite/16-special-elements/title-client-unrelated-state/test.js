import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.title.client-unchanged', 'svelte-head.title.client-several'],
	description:
		'The effect of a title element does not run when no state that its title text reads changes: after the first title changed, a change of state that no title reads leaves document.title alone',
	kind: 'runtime',
	html: '<output>0</output><button>a</button><button>c</button>',
	head: '<title>B</title>',
	test({ target, flushSync, document, assert }) {
		const [output] = target.querySelectorAll('output');
		const [a, c] = target.querySelectorAll('button');
		assert.equal(document.title, 'B');
		c.click();
		flushSync();
		assert.equal(output.textContent, '1');
		assert.equal(document.title, 'B');
		a.click();
		flushSync();
		assert.equal(document.title, 'A!');
		c.click();
		flushSync();
		assert.equal(output.textContent, '2');
		assert.equal(document.title, 'A!');
	}
});
