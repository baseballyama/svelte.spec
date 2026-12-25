<svelte:options customElement={{ tag: 'ce-f-p1905-host-02', props: { b: { type: 'Boolean' } } }} />

<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	export let a;
	export let b = 1;
	export let c = null;
	$: console.log('0 ' + 'a=' + show(a) + '|' + 'b=' + show(b) + '|' + 'c=' + show(c));
	$: console.log('1 ' + 'a=' + show(a) + '|' + 'b=' + show(b));
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'b') b = value;
		if (name === 'c') c = value;
	}
</script>

<p>{'a=' + show(a) + '|' + 'b=' + show(b) + '|' + 'c=' + show(c)}</p>
