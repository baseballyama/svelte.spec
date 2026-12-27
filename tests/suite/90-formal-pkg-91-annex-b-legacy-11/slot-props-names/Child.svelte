<script>
	let o = { slot: 'os', name: 'on' };
</script>

<p><slot name="x" slot="q" a="1" /></p><p><slot name="x" slot="q" a="2" {...o} /></p><button onclick={() => { o = {} }}>x</button>
