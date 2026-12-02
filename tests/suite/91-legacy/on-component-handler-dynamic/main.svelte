<script>
	import Button from './Button.svelte';
	let count = 0;
	let handler = () => (count += 1);
</script>

<button on:click={() => (handler = () => (count += 10))}>update</button>
<Button on:click={handler}>{count}</Button>
<Button on:click|once={handler}>{count}</Button>
