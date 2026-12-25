<svelte:options customElement={{ tag: 'ce-f-p1905-host-set-sync', props: { n: { type: 'Number' }, on: { type: 'Boolean' }, r: { reflect: true }, extra: {} } }} />

<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	let { n = 3, on = true, r = "f", p = $bindable() } = $props();
	$effect(() => console.log('0 ' + 'n=' + show(n)));
	$effect(() => console.log('1 ' + 'on=' + show(on) + '|' + 'r=' + show(r)));
	$effect.pre(() => console.log('2 ' + 'p=' + show(p)));
	$effect(() => console.log('3 ' + 'p=' + show(p) + '|' + 'n=' + show(n)));
	export function assign(name, value) {
		if (name === 'n') n = value;
		if (name === 'on') on = value;
		if (name === 'r') r = value;
		if (name === 'p') p = value;
	}
</script>

<p>{'n=' + show(n) + '|' + 'on=' + show(on) + '|' + 'r=' + show(r) + '|' + 'p=' + show(p)}</p>
