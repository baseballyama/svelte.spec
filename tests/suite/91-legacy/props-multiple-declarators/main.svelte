<script>
	import Child from './Child.svelte';
	let a = 1;
</script>

<Child {a} c="C" />
<button on:click={() => a++}>x</button>
