import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.legacy-store-subscription"],
	description: "With runes: false, $state is the subscription of a store named state; calling it calls the store value",
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<p>42</p>'
});
