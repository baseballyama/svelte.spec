<script>
	const initial = (value) => value;
	let n = $state(initial(1));
</script>

<section>{#if n}<p>{c}{d}</p>{@const a = b + 1}{@const { e } = { e: b }}{@const c = n + 1}{@const b = c * 2}{@const d = b + c}<i>{a}</i><b>{e}</b><u>{b}</u>{/if}</section>
