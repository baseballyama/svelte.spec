<script>
	let obj = { n: 1 };
	$: console.log('obj', obj.n);
</script>

<button on:click={() => { obj.n = 2; obj = obj; }}>same</button>
<button on:click={() => (obj = { n: 3 })}>new</button>
<p>{obj.n}</p>
