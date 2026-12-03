<script>
	import Child from './Child.svelte';
	let show = true;
	let n = 0;
</script>

{#if show}
	<Child {n} />
{/if}
<button class="toggle" on:click={() => (show = !show)}>toggle</button>
<button class="inc" on:click={() => n++}>inc</button>
