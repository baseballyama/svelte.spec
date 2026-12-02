<script>
	import Child from './Child.svelte';
	let show = false;
	let items = [];
</script>

{#if show}
	<Child />
{/if}
{#each items as _}
	<Child />
{/each}
<span>root</span>
