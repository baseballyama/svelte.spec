<script>
	import './Item.svelte';

	let show = $state(true);
</script>

<button class="toggle" onclick={() => (show = !show)}>toggle</button>
{#if show}
	<ce-t-template-if-item></ce-t-template-if-item>
{/if}
