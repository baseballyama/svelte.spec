<svelte:options runes={false} />

<script>
	let n = 0;
	let o = { a: 'a' };
</script>

<p><slot v={n} {o} /></p>{#if n}<u><slot name="x" v={'x' + n} /></u>{/if}<button onclick={() => { n += 1; o = { a: 'b' } }}>n</button>
