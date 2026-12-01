import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.invalid-this-warning', 'svelte-element.create'],
	description: 'A this value that is not a single expression uses its first chunk as the tag',
	kind: 'runtime',
	warnings: ['svelte_element_invalid_this', 'svelte_element_invalid_this'],
	html: '<h>a</h><section>b</section>'
});
