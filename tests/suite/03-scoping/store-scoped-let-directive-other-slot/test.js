import { defineTest } from '#harness';

export default defineTest({
	spec: ['store.sub.scoped', 'store.sub.declared-store'],
	description: 'A let: directive of a component does not shadow a store name in the content of a named slot',
	kind: 'runtime',
	html: '1<p slot="x">0</p>'
});
