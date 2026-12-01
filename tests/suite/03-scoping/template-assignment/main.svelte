<script>
	let count = $state(0);
	let o = $state({ n: 0 });
	let plain = 0;
	function readPlain() {
		return plain;
	}
</script>

<button onclick={() => (count += 2)}>a</button>
<button onclick={() => o.n++}>b</button>
<button onclick={() => { plain = 5; console.log(readPlain()); }}>c</button>
<output>{count} {o.n}</output>
