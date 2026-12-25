<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	let a_fallback = $state.raw(1);
	let b_fallback = $state.raw(2);
	let c_fallback = $state.raw(0);
	let { a = a_fallback, b = $bindable(b_fallback), c = c_fallback } = $props();
	$effect(() => console.log('0 ' + 'a=' + show(a)));
	$effect(() => console.log('1 ' + 'b=' + show(b) + '|' + 'c=' + show(c)));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
		if (name === 'c') c = value;
		if (name === 'a_fallback') a_fallback = value;
		if (name === 'b_fallback') b_fallback = value;
		if (name === 'c_fallback') c_fallback = value;
	}
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b) + '|' + 'c=' + show(c)}</p>
