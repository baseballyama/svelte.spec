<svelte:options runes />

<script>
	import { called, say } from './run.js';
	import C27 from './C27.svelte';
	let { p } = $props();
	$effect(() => {
		called('$effect', 44);
		say(43, p);
	});
</script>

<C27 p={p} />
