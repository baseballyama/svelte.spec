<script>
	import Child from './Child.svelte';
	let a = { b: [1] };
</script>

<Child {a} />
<button on:click={() => { a.b[0] = 2; a = a; }}>go</button>
