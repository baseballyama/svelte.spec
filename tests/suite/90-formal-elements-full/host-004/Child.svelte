<svelte:options customElement={{ props: { label: { reflect: true, type: "Boolean" }, flag: { attribute: "data-flag", reflect: true, type: "Number" }, a: { reflect: true, type: "Number" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","flag"];
</script>

<script>
	let { label = "x", a = 3, fooBar, ...rest } = $props();
	const id = ++count;
	export function assign(k, v) {
		if (k === 'label') label = v; else if (k === 'a') a = v; else if (k === 'fooBar') fooBar = v;
	}
</script>

<i>{id}</i><p>{'label=' + show(label) + '|' + 'a=' + show(a) + '|' + 'fooBar=' + show(fooBar)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
