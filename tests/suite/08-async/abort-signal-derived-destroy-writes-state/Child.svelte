<script>
	import { getAbortSignal } from 'svelte';

	let { count, aborted = $bindable() } = $props();

	let der = $derived.by(() => {
		const signal = getAbortSignal();
		signal.addEventListener('abort', () => {
			aborted++;
		});
		return count;
	});
</script>

{der}
