import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.expression-tag.stringify', 'markup.expression-tag.update', 'markup.expression-tag.server'],
	description: 'A conditional expression that chooses between 0 and -0 is not a constant: the division by its value follows the condition',
	kind: 'runtime',
	html: '<button>toggle</button><p>-Infinity</p>',

	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><p>Infinity</p>');
	}
});
