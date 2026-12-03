import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.children'],
	description: 'A svelte:fragment without a slot attribute is implicit children content (ported from runtime-runes/slot-svelte-fragment-render-tag)',
	kind: 'runtime',
	html: '<div><p>bar</p></div>'
});
