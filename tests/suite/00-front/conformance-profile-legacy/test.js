import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.profile.legacy'],
	description: 'A component without runes is compiled in legacy mode: export let declares a prop and $: a reactive declaration',
	kind: 'runtime',
	props: { name: 'abc' },
	html: '<p>ABC</p>'
});
