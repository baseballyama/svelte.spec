import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.reactive', 'component.name.dotted'],
	description: 'A dotted component name is re-evaluated in runes mode: a change of the property switches the component',
	kind: 'runtime',
	html: '<button>swap</button><p>A</p>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><p>B</p>');
		assert.deepEqual(logs, ['mount A', 'destroy A', 'mount B']);
	}
});
