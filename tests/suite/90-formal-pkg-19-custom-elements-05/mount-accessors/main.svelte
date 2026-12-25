<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	let { a = 1, b = "f", c, d = $bindable(4) } = $props();
	$effect(() => console.log('0 ' + 'a=' + show(a)));
	$effect(() => console.log('1 ' + 'b=' + show(b) + '|' + 'c=' + show(c)));
	$effect.pre(() => console.log('2 ' + 'a=' + show(a) + '|' + 'd=' + show(d)));
	$effect(() => console.log('3 ' + ''));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
		if (name === 'c') c = value;
		if (name === 'd') d = value;
	}
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b) + '|' + 'c=' + show(c) + '|' + 'd=' + show(d)}</p>
