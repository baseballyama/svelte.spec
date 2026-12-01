<script>
	import Child from './Child.svelte';
	let n = $state(0);
	let show = $state(true);
</script>

<button onclick={() => { n++; show = false; }}>go</button>
{#if show}
	<Child {n} />
{/if}
