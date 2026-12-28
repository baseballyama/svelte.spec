import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.expression-tag.static'],
	description:
		'An assignment to a plain variable does not update the text run that reads it',
	kind: 'runtime',
	html: '<button>set</button> <p>1</p>',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync, tick }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>set</button> <p>1</p>');
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>set</button> <p>1</p>');
	}
});
