<script>
	let n = 1;
	let parity;
	let log = [];
	$: {
		log = [...log, n];
	}
	$: if (n % 2 === 0) parity = 'even';
	else parity = 'odd';
</script>

<button on:click={() => n++}>{n}</button>
<p>{parity} {log.join(',')}</p>
