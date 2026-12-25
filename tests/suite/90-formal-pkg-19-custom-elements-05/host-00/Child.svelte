<svelte:options customElement={{ tag: 'ce-f-p1905-host-00', props: { a: { type: 'Number' }, b: {} } }} />

<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	let { a = "f", b = 1 } = $props();
	let total_value = $state.raw(5);
	export { total_value as total };
	export { a as same };
	$effect(() => console.log('0 ' + 'a=' + show(a) + '|' + 'b=' + show(b)));
	$effect.pre(() => console.log('1 ' + 'a=' + show(a)));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
		if (name === 'total') total_value = value;
	}
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b)}</p>
