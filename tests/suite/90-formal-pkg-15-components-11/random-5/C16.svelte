<svelte:options runes />

<script>
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	get(53, 'a');
	get(54, 'b');
	get(55, 'a');
	get(56, 'b');
	export function x() {
		return p;
	}
</script>

{vars[1]};{2};
