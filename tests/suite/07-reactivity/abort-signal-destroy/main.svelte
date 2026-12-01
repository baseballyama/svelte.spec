<script>
	import { getAbortSignal } from 'svelte';
	let show = $state(true);
</script>

{#if show}
	{(() => {
		$effect(() => {
			getAbortSignal().addEventListener('abort', () => console.log('aborted'));
			return () => console.log('teardown');
		});
		return '';
	})()}
{/if}
<button onclick={() => (show = false)}>hide</button>
