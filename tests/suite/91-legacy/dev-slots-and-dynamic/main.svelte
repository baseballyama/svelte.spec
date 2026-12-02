<script>
	import Box from './Box.svelte';
	import Other from './Other.svelte';
	let n = 1;
	let current = Box;
</script>

<svelte:component this={current} {n} let:item>
	<svelte:fragment slot="title">T</svelte:fragment>
	<b>{item}</b>
</svelte:component>
<button on:click={() => n++}>inc</button>
<button on:click={() => (current = Other)}>swap</button>
