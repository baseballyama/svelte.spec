import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern', 'each.context-pattern.default-once'],
	description: 'A default value of the context pattern is evaluated once per item whose part is undefined, not once per read (svelte test each-block-default-arg)',
	kind: 'runtime',
	html: '<div>1 1 1</div><div>2 2 2</div><div>1 1 1</div><p>2</p>'
});
