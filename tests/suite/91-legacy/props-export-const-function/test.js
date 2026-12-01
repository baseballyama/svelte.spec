import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.exports'],
	description: 'Exported const, function and class declarations, and export specifiers of other bindings, are exports of the instance, not props',
	kind: 'runtime',
	html: '<p>1</p><button>x</button>',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [[1, 'hi x', 'function', 'l']]);
	}
});
