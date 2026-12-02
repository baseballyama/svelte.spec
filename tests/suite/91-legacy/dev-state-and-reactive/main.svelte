<script>
	let count = 0;
	let obj = { n: 0 };
	$: doubled = count * 2;
	$: console.log('reactive', doubled, obj.n);
</script>

<button on:click={() => count++}>{count}</button>
<button on:click={() => obj.n++}>{obj.n}</button>
<p>{doubled}</p>
