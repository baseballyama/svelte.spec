<script>
	const initial = (value) => value;
	let n = initial(4);
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

<section><svelte:boundary>{@const a = log('a', b + 1)}{@const b = log('b', n)}<p>{a}</p></svelte:boundary></section>
