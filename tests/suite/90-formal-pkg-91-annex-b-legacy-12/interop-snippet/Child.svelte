<svelte:options runes={false} />

<script>
	let n = 1;
</script>

<slot v={n}>none</slot><hr><slot name="item" v={'i' + n} o={[n, 'y']} {...{ w: 'w' + n }}>none</slot>{#each [1, 2] as i}<slot name="item" v={i} o={[]} />{/each}<slot name="other">fallback</slot><slot name="children">not children</slot><button onclick={() => { n += 1 }}>n</button>
