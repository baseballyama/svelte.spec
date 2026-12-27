<svelte:options runes />

<script>
	import { get } from './run.js';
	import C4 from './C4.svelte';
	let { p } = $props();
	get(1, 'a');
	get(2, 'b');
	get(3, 'c');
	export function x() {
		return p;
	}
</script>

{p};<C4 p={0} />
