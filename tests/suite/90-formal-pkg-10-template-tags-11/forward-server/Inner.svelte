<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

<section>{#if n}{@const a = b + 1}{@const b = n}<p>ok</p>{/if}</section>
