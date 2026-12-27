<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

<section><svelte:boundary>{let c = $state(n)}{const k = c * 10}<p>{c}</p>{#snippet pending()}<i>{c}|{k}</i>{/snippet}</svelte:boundary></section>
