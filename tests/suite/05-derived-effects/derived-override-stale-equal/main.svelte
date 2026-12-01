<script>
	let n = $state(5);
	let d = $derived(n);
	function go() {
		console.log(d);
		n = 6;
		d = 5;
		console.log(d);
	}
</script>

<button onclick={go}>go</button>
<p>{d}</p>
