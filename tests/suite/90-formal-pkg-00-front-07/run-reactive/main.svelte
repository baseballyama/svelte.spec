<script>
	export let n = 1;
	let a = 2;
	$: twice = sum + sum;
	$: sum = a + n;
</script>

<button on:click={() => { a = 10; n += 1; }}>x</button>
<button on:click={() => (n = 0)}>y</button>
<p>{sum}</p>
<p>{twice + a}</p>
