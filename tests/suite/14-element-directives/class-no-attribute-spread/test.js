import { defineTest } from '#harness';

export default defineTest({
	spec: ['class.no-attribute', 'class.spread', 'class.server'],
	description: 'On an element with spread attributes, after mounting and in server rendering there is no class attribute when the class of the merged object and the directives give an empty class set; a later non-empty set adds the class',
	kind: 'runtime',
	html: '<button>change</button><p></p><p></p><p></p><p id="x"></p>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		const last = target.querySelectorAll('p')[3];
		assert.deepEqual([...last.classList], ['b']);
		assert.equal(last.id, 'y');
	}
});
