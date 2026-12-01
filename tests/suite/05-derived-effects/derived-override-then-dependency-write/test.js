import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.override.reset', 'derived.server.override'],
	description: 'When a dependency of a derived assigned during initialization is written afterwards, the client recomputes the derived and the server keeps the assigned value',
	kind: 'runtime',
	html: '<p>14</p>',
	ssrHtml: '<p>10</p>'
});
