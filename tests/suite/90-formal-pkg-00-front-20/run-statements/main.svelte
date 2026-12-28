<script>
	export let n = 1;
	let o = { k: 2 };
	let idle = 0;
	let sum;
	$: console.log(sum + idle);
	$: {
		sum = twice + o.k;
	}
	$: twice = n + n;
</script>

<button on:click={() => (n += 1)}>a</button>
<button on:click={() => (o.k = 10)}>b</button>
<button on:click={() => (idle = 0)}>c</button>
<button on:click={() => (sum = 0)}>d</button>
<p>{sum}</p>
<p>{twice}</p>
