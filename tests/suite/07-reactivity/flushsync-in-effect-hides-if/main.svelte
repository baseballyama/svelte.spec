<script>
	import { flushSync } from 'svelte';

	let show = $state(true);
	let go = $state(false);

	$effect(() => {
		if (!go) return;
		show = false;
		flushSync();
		console.log(document.querySelector('p') === null);
	});
</script>

{#if show}<p>shown</p>{/if}
<button onclick={() => (go = true)}>go</button>
