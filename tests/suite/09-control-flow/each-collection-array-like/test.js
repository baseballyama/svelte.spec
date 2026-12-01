import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.render', 'each.collection.array', 'each.collection.array-like', 'each.collection.iterable', 'each.server'],
	description: 'Arrays, array-like objects (missing elements are undefined), Set, Map, generators, other iterables and strings are rendered in iteration order',
	kind: 'runtime',
	html: `
		<p>[0:a][1:b]</p>
		<p>[0:a][1:undefined][2:c]</p>
		<p>[0:x][1:y]</p>
		<p>[0:k1=1][1:k2=2]</p>
		<p>[0:g1][1:g2]</p>
		<p>[0:i1][1:i2]</p>
		<p>[0:a][1:b]</p>
	`
});
