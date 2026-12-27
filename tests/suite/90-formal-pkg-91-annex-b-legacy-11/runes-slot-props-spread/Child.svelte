<svelte:options runes={true} />

<script>
	let o = $state({ a: 'oa', b: 'ob', name: 'on' });
	let u = $state({ b: 'ub', c: 'uc' });
</script>

<slot a="1" {...o} {...u} b="2" c="3" /><button onclick={() => { u = { c: 'c2' } }}>x</button><button onclick={() => { o = { b: 'b3' } }}>x</button><button onclick={() => { u = {} }}>x</button>
