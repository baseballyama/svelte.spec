<script>
	import { getAbortSignal } from 'svelte';
	let aborted = $state(0);
	let count = $state(0);
	let der = $derived.by(() => {
		getAbortSignal().addEventListener('abort', () => { aborted++; });
		return count;
	});
</script>
<p>{der}:{aborted}</p>
<button onclick={() => count++}></button>
