<script>
	let a = $state(false);
	let b = $state(false);
	let key = $state(0);
	const c = $derived(a || b);
	const d = $derived(c);
	const e = $derived(d);
</script>

<button onclick={() => key++}>replace reader</button>
<button onclick={() => (a = true)}>a</button>
{#key key}
	<p>{(console.log('render ' + key), e)}</p>
{/key}
