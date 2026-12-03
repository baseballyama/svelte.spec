<script>
	import Show from './Show.svelte';
</script>

<Show>
	<div>
		{#snippet inner()}<b>inner</b>{/snippet}
		{@render inner()}
	</div>
</Show>
