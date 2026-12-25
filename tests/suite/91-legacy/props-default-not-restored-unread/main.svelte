<script>
	import Child from './Child.svelte';
	let p = undefined;
	let show = false;
</script>

<Child {p} {show} />
<button on:click={() => (p = 'given')}>give</button>
<button on:click={() => (p = undefined)}>clear</button>
<button on:click={() => (show = true)}>show</button>
