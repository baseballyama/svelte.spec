import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.props.exports'],
	description: 'Values passed by the parent under the names of exported const, function and specifier bindings do not change them; they are properties of the instance',
	kind: 'runtime',
	html: '<p>const fn c</p><button>x</button>',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [['const', 'fn', 'c']]);
	}
});
