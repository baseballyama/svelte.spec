<svelte:options customElement={{ tag: 'ce-f-p1905-host-05', props: { b: {} } }} />

<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	export let a = null;
	export let b;
	export let c = null;
	$: console.log('0 ' + 'b=' + show(b) + '|' + 'c=' + show(c));
	$: console.log('1 ' + 'a=' + show(a) + '|' + 'c=' + show(c));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
		if (name === 'c') c = value;
	}
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b) + '|' + 'c=' + show(c)}</p>
