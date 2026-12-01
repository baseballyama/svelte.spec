<script>
	import Child from './Child.svelte';
	let b = 1;
</script>

<Child a={0} {b} c="C" />
<button on:click={() => b++}>parent</button>
