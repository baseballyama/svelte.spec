<script>
	let base = $state('7');
	let a = $derived(base);
	let b = $derived(base);

	const post = a++;
	const pre = --b;
</script>

<p>{typeof post} {post} {typeof a} {a}</p>
<p>{typeof pre} {pre} {typeof b} {b}</p>
