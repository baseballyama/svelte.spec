<script>
	let a = $state(false);
	let b = $state(false);
	const c = $derived(a);
	const d = $derived(c);
</script>

<button onclick={() => (a = !a)}>a</button>
<button onclick={() => (b = !b)}>b</button>
<p>{a} {b} {c} {a || b ? d : "null"}</p>
