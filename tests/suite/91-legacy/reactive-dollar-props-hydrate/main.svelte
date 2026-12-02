<script>
	import Child from './Child.svelte';
	let a = 1;
	let b = 'x';
</script>

<Child {a} {b} />
<button on:click={() => a++}>a</button>
