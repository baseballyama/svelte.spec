<script>
	import Child from './Child.svelte';
	let a = 1;
	let b = 1;
</script>

<Child {a} {b} />
<button on:click={() => a++}>a</button>
<button on:click={() => b++}>b</button>
