<svelte:options customElement={{ props: { fooBar: { type: "Boolean" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { fooBar, n = false, ...rest } = $props();
	const id = ++count;
	export function assign(k, v) {
		if (k === 'fooBar') fooBar = v; else if (k === 'n') n = v;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
