<script>
	let n = $state(1);
	function load(v) {
		return Promise.resolve(v);
	}
</script>

<button onclick={() => n++}>inc</button>
<output>{#await await load(n)}<i>pending</i>{:then v}<b>{v}</b>{/await}</output>
