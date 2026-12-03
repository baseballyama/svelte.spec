<svelte:options customElement={{ props: { fooBar: { reflect: true }, flag: { reflect: true, type: "Boolean" }, label: { reflect: true, type: "Number" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { fooBar = "x", flag = true, label, n = true, ...rest } = $props();
	const id = ++count;
	export function assign(k, v) {
		if (k === 'fooBar') fooBar = v; else if (k === 'flag') flag = v; else if (k === 'label') label = v; else if (k === 'n') n = v;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'flag=' + show(flag) + '|' + 'label=' + show(label) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
