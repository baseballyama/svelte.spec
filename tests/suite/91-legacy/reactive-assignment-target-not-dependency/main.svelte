<script>
	let a = 0;
	let out = { v: 0 };
	let log = [];
	$: out.v = a;
	$: { log = [...log, a]; }
</script>

<button on:click={() => (a += 1)}>a</button>
<button on:click={() => (out = { v: 99 })}>out</button>
<p>{out.v} {log.join(',')}</p>
