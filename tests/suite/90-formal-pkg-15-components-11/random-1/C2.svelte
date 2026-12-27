<svelte:options runes />

<script>
	import { onMount } from 'svelte';
	import { called, get } from './run.js';
	let { p } = $props();
	get(1, 'a');
	onMount(() => {
		called('onMount', 4);
		get(2, 'b');
		get(3, 'a');
	});
	export function x() {
		return p;
	}
</script>

t5;
