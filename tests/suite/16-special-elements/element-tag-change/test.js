import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.tag-change'],
	description: 'Changing the tag recreates the element and its content and updates bind:this',
	kind: 'runtime',
	html: '<p><input></p><button>change</button><output>p</output>',
	ssrHtml: '<p><input></p><button>change</button><output></output>',
	test({ target, flushSync, logs, assert }) {
		const input = target.querySelector('input');
		input.value = 'typed';
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<h1><input></h1><button>change</button><output>h1</output>');
		assert.notEqual(target.querySelector('input'), input);
		assert.equal(target.querySelector('input').value, '');
		assert.deepEqual(logs, ['action p', 'destroy p', 'action h1']);
	}
});
