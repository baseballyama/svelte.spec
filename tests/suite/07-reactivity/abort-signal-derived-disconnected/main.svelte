<script>
	import { getAbortSignal } from 'svelte';
	let count = $state(0);
	let show = $state(true);
	let d = $derived.by(() => {
		getAbortSignal().addEventListener('abort', () => console.log('derived aborted'));
		return count;
	});
</script>

{#if show}<p>{d}</p>{/if}
<button onclick={() => (show = false)}>hide</button>
