<script>
	let n = $state(1);
	function log(v) {
		console.log('eval ' + v);
		return v;
	}
</script>

<button onclick={() => n++}>inc</button>
<p>{plain} {n}</p>
{const plain = log(n * 10)}
