<script>
	import Child from './Child.svelte';
	let show = $state(true);
</script>

<button onclick={() => (show = false)}>hide</button>
{#if show}
	<Child name="outer">
		<Child name="inner-1" />
		<Child name="inner-2" />
	</Child>
{/if}
