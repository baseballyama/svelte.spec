<script>
	import Child from './Child.svelte';

	let count = $state(0);
	let show = $state(true);
</script>

<button onclick={() => (show = false)}>hide</button>
<button onclick={() => count++}>inc</button>
{#if show}
	<Child {count} />
{/if}
