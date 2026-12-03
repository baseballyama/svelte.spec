import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.children', 'snippet.props.children-reactive'],
	description: 'The content of svelte:component becomes the children prop, and it is reactive',
	kind: 'runtime',
	html: '<button>inc</button><div>content 1</div>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><div>content 2</div>');
	}
});
