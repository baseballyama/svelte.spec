<script>
	let n = 0;
</script>

<p><slot v={'L' + n} /></p><button onclick={() => { n += 1 }}>x</button>
