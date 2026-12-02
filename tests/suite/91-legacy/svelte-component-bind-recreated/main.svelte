<script>
	import Green from './Green.svelte';
	import Red from './Red.svelte';
	let x = true;
	let foo = 'one';
</script>

<svelte:component this={x ? Green : Red} bind:foo />
<button on:click={() => (x = !x)}>swap</button>
<span>{foo}</span>
