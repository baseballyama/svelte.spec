<script>
	let a = 1;
	let b;
	$: b = a + 1;
</script>

<button on:click={() => (b = 40)}>x</button>
<button on:click={() => (a = 7)}>y</button>
<p>{a}</p>
<p>{b}</p>
