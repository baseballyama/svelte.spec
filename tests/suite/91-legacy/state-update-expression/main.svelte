<script>
	let n = 0;
	let log = '';
	function go() {
		const a = n++;
		const b = ++n;
		log = a + ',' + b;
	}
	function down() {
		const c = n--;
		const d = --n;
		log = c + ',' + d;
	}
</script>

<button on:click={go}>go</button>
<button on:click={down}>down</button>
<p>{n} {log}</p>
