<script>
	import Child from './Child.svelte';
	let colors = ['red', 'blue'];
</script>

<button on:click={() => (colors = [...colors, 'green'])}>add</button>
<button on:click={() => (colors = colors.slice(1))}>remove</button>
{#each colors as color}<Child --color={color} />{/each}
