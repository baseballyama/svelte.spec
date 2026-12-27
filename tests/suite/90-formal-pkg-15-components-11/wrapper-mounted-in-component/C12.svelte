<svelte:options runes />

<script>
	import { get } from './run.js';
	import C13 from './C13.svelte';
	let { p } = $props();
	get(26, 'a');
	get(27, 'b');
	get(28, 'c');
	export function x() {
		return p;
	}
</script>

{p};<C13 p={0} />
