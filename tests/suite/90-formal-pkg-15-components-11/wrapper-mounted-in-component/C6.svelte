<svelte:options runes />

<script>
	import { get } from './run.js';
	import C7 from './C7.svelte';
	let { p } = $props();
	get(9, 'a');
	get(10, 'b');
	get(11, 'c');
	export function x() {
		return p;
	}
</script>

{p};<C7 p={0} />
