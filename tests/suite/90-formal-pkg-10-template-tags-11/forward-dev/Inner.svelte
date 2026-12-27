<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

<section>{#if n}{@const c = n}{@const a = c + b}{@const b = n}<p>ok</p>{/if}</section>
