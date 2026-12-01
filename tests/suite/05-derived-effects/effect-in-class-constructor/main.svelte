<script>
	import Child from './Child.svelte';
	let show = $state(true);
	let n = $state(0);
</script>

<button onclick={() => n++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	<Child {n} />
{/if}
