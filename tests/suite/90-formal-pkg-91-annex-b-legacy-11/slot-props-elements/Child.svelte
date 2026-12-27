<script>
	let n = 1;
	let m = 10;
</script>

<slot name="x" v={n} w="w" /><slot name="x" v={m} w={n + m} /><button onclick={() => { n += 1 }}>x</button><button onclick={() => { m += 1 }}>x</button>
