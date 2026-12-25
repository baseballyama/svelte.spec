<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	let { a, b = 0 } = $props();
	$effect(() => console.log('0 ' + 'a=' + show(a)));
	$effect.pre(() => console.log('1 ' + 'a=' + show(a)));
	$effect(() => console.log('2 ' + 'b=' + show(b)));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
	}
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b)}</p>
