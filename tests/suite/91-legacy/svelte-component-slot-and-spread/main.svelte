<script>
	import Box from './Box.svelte';
	let props = { a: 1, b: 2 };
</script>

<svelte:component this={Box} {...props}>
	<i slot="x">named</i>
	<b>default</b>
</svelte:component>
<button on:click={() => (props = { a: 3, b: 4 })}>x</button>
