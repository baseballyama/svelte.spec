<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

<section><svelte:boundary>{@const x = n + 1}<p>{x}</p>{#snippet pending()}<i>{x}</i>{/snippet}</svelte:boundary></section>
