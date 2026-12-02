<script>
	export let unused = 0;
	let obj = { a: 1 };
	let count = 0;
	const get = () => obj.a + count;
</script>

<p>{get()}</p>
<p>{obj.a}</p>
<button on:click={() => count++}>count</button>
<button on:click={() => (obj = { a: obj.a + 1 })}>obj</button>
