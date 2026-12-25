<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	let { a = "f", b } = $props();
	$effect(() => console.log('0 ' + 'a=' + show(a) + '|' + 'b=' + show(b)));
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b)}</p>
