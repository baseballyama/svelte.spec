<script>
	import Child from './Child.svelte';
	let p = undefined;
	let show = false;
</script>

<Child {p} {show} />
<button on:click={() => { p = 'given'; p = undefined; }}>give</button>
<button on:click={() => (show = true)}>show</button>
