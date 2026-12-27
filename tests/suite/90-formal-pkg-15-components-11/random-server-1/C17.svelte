<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	import C18 from './C18.svelte';
	let { p } = $props();
	$effect(() => {
		called('$effect', 60);
		say(59, p + vars[0]);
	});
	onDestroy(() => {
		called('onDestroy', 62);
		get(61, 'b');
	});
</script>

<C18 p={vars[1]} />
