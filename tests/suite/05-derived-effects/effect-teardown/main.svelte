<script>
	import Child from './Child.svelte';
	let n = $state(0);
	let show = $state(true);
</script>

<button onclick={() => n++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	<Child {n} />
{/if}
