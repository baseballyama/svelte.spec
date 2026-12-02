import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-pattern', 'each.context-pattern.default-once'],
	description: 'In development mode, a default value of the context pattern is evaluated once per item whose part is undefined',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<div>1 1 1</div><div>2 2 2</div><div>1 1 1</div><p>2</p>'
});
