<script>
	let n = 1;
</script>

<div><slot v={n} l={[n, 'k']} /></div><button onclick={() => { n += 1 }}>n</button>
