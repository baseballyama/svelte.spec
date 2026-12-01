import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.lazy.recompute', 'derived.server.memo'],
	description: 'When a dependency of a derived read during initialization is written afterwards, a later read is recomputed on the client and returns the memoized value on the server',
	kind: 'runtime',
	html: '<p>3 24</p>',
	ssrHtml: '<p>3 3</p>'
});
