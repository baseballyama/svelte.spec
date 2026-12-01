<script>
	let a = 0;
	let total = 0;
	$: total += a;
</script>

<button on:click={() => (a += 1)}>a</button>
<button on:click={() => (total = 100)}>t</button>
<p>{total}</p>
