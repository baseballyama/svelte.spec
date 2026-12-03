import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.dynamic.reactive', 'component.name.evaluation', 'await.then-update'],
	description: 'A component name bound by the value of an await block (here a non-promise value) refers to that value and follows it: when the value changes, the component element inside the kept then branch switches from A to B while a sibling instance in the same branch is not destroyed',
	kind: 'runtime',
	html: '<button>swap</button><p>A</p><p>s</p>',

	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['A mount', 'Sibling mount']);
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>swap</button><p>B</p><p>s</p>');
		// the branch was not rebuilt: only the component element changed
		assert.deepEqual(logs.slice(2).sort(), ['A destroy', 'B mount']);
	}
});
