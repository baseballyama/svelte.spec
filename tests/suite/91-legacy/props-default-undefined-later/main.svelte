<script>
	import Child from './Child.svelte';
	let a = 'x';
	let b = undefined;
</script>

<Child value={a} />
<Child value={b} />
<button on:click={() => { a = undefined; b = 'y'; }}>1</button>
<button on:click={() => { b = undefined; }}>2</button>
