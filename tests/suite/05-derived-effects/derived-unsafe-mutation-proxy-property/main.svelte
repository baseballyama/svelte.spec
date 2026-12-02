<script>
	let obj = $state({ count: 0, seen: 0 });
	let d = $derived.by(() => {
		obj.seen += 1;
		return obj.count;
	});
	$effect(() => {});
</script>

<p>{d}</p>
