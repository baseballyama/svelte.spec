import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.server.fallback', 'props.rest.contents'],
	description: 'During server rendering the rest binding is an ordinary object holding the props not named in the pattern',
	kind: 'ssr',
	props: { a: 1, b: 2, c: 3 },
	html: '<p>b,c 2 true</p>'
});
