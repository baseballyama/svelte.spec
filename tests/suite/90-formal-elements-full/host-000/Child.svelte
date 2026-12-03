<svelte:options customElement={{ props: { label: { type: "Number" }, flag: { type: "String" }, n: { reflect: true, type: "String" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { label, flag, n = true, a, ...rest } = $props();
	const id = ++count;
	export function assign(k, v) {
		if (k === 'label') label = v; else if (k === 'flag') flag = v; else if (k === 'n') n = v; else if (k === 'a') a = v;
	}
</script>

<i>{id}</i><p>{'label=' + show(label) + '|' + 'flag=' + show(flag) + '|' + 'n=' + show(n) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
