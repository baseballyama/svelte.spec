<script>
	let n = 1;
</script>

<p><slot name="x" /></p><slot name="y" v={n} /><u><slot>none</slot></u><button onclick={() => { n += 1 }}>x</button>
