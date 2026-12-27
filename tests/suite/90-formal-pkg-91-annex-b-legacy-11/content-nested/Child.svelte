<script>
	let n = 0;
</script>

<div><slot v={'v' + n} w={'w' + n} /><button onclick={() => { n += 1 }}>x</button></div>
