<script>
	import Child from './Child.svelte';
	let ph = 'x';
</script>

<Child a={1} b={2} c={4} placeholder={ph} id="i" />
<button on:click={() => (ph = 'y')}>x</button>
