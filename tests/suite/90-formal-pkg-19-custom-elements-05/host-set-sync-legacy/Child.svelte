<svelte:options customElement={{ tag: 'ce-f-p1905-host-set-sync-legacy', props: { n: { type: 'Number' } } }} />

<script module>
	const show = (v) => typeof v + ':' + String(v);
</script>

<script>
	export let n = 3;
	export let m = 4;
	$: console.log('0 ' + 'n=' + show(n));
	$: console.log('1 ' + 'n=' + show(n) + '|' + 'm=' + show(m));
	export function assign(name, value) {
		if (name === 'n') n = value;
		if (name === 'm') m = value;
	}
</script>

<p>{'n=' + show(n) + '|' + 'm=' + show(m)}</p>
