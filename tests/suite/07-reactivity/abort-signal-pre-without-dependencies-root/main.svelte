<script>
	import { getAbortSignal } from 'svelte';

	const stop = $effect.root(() => {
		$effect.pre(() => {
			getAbortSignal().addEventListener('abort', () => console.log('aborted'));
		});
	});
</script>

<button onclick={stop}>stop</button>
