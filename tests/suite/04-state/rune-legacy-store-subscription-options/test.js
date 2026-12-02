import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.legacy-store-subscription"],
	description: "With <svelte:options runes={false} />, $state(...) and $state.raw(...) call the value of the store subscription $state",
	kind: 'runtime',
	html: '<p>42 2</p>'
});
