<script>
	import Child from './Child.svelte';
	let show = true;
	let a;
</script>

<button on:click={() => (show = false)}>hide</button>
{#if show}
	<Child bind:answer={a} />
{/if}
<p>{String(a)}</p>
