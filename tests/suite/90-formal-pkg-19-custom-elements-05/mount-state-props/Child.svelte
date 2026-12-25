<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	let { a = 7, b = $bindable(8), c = $bindable(9) } = $props();
	$effect(() => console.log('0 ' + 'a=' + show(a)));
	$effect(() => console.log('1 ' + 'b=' + show(b)));
	$effect(() => console.log('2 ' + 'b=' + show(b) + '|' + 'c=' + show(c)));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
		if (name === 'c') c = value;
	}
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b) + '|' + 'c=' + show(c)}</p>
