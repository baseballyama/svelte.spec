<svelte:options customElement={{ tag: 'ce-f-p1905-host-06', props: { a: { type: 'Number' }, b: { reflect: true, type: 'Boolean' } } }} />

<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	export let a;
	export let b = 1;
	$: console.log('0 ' + 'a=' + show(a) + '|' + 'b=' + show(b));
	$: console.log('1 ' + 'a=' + show(a));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
	}
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b)}</p>
