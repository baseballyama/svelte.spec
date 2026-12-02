import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dependencies', 'legacy.state.const-mutation'],
	description: 'A reactive statement that assigns a member of a const object depends on the read object, not on the assigned one, and its mutation updates the template (ported from runtime-legacy/reactive-value-mutate-const)',
	kind: 'runtime',
	html: '<button>Mutate a</button><div>{}</div>',
	test({ target, assert, flushSync }) {
		target.querySelector('button').click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>Mutate a</button><div>{"foo":42}</div>');
	}
});
