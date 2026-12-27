<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	let o = $state(initial(null));
</script>

<section><svelte:boundary>{@const { x } = { x: n + 1 }}<p>{o.p}</p>{#snippet failed()}<b>{x}</b>{/snippet}</svelte:boundary></section>
