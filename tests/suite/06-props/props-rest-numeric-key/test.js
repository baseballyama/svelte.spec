import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.rest.contents'],
	description: 'A property destructured with a numeric key is excluded from the rest object',
	kind: 'runtime',
	html: '<p>one|["y"]|undefined|false</p>'
});
