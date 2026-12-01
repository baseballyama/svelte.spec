import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.bind-this-null'],
	description: 'When the tag becomes falsy and the element is removed, bind:this is set to null',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>x</p><button>remove</button><output>p</output>',
	test({ target, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'null');
		assert.equal(target.querySelector('p'), null);
	}
});
