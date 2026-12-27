<svelte:options runes />

<script>
	import { called, say } from './run.js';
	import C15 from './C15.svelte';
	let { p } = $props();
	$effect(() => {
		called('$effect', 44);
		say(43, p);
	});
</script>

<C15 p={p} />
