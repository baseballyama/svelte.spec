<svelte:options runes />

<script>
	import { get } from './run.js';
	import C10 from './C10.svelte';
	let { p } = $props();
	get(18, 'a');
	get(19, 'b');
	get(20, 'c');
	export function x() {
		return p;
	}
</script>

{p};<C10 p={0} />
