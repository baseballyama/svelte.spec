import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.runtime.exports', 'conformance.runtime.exports.legacy'],
	description: 'The legacy profile provides createEventDispatcher, beforeUpdate and afterUpdate of svelte and the 13 exports of svelte/legacy, each a function (the entry component is in legacy mode)',
	kind: 'runtime',
	html: '<p>ok</p>'
});
