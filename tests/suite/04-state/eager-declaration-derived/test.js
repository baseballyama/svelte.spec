import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.eager.outside-reaction", "state.eager.server"],
	description: "$state.eager as the initializer of a declaration, outside a reaction, evaluates to the value of its argument (port of runtime-runes/state-eager-declaration)",
	kind: 'runtime',
	html: '<p>20</p>'
});
