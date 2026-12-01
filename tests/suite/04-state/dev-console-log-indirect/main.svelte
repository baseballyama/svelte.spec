<script>
	const p = $state({ a: 1 });
	const log = console.log;
</script>

<button
	onclick={() => {
		console['log'](p.a, p);
		log(p.a, p);
	}}>log</button
>
