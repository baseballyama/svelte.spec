<svelte:options customElement={{ props: { fooBar: { attribute: "data-foobar", reflect: true, type: "Number" }, label: { attribute: "data-label", type: "Boolean" }, a: { type: "Boolean" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x"];
</script>

<script>
	let { fooBar = 3, label = 3, a, ...rest } = $props();
	const id = ++count;
	export function assign(k, v) {
		if (k === 'fooBar') fooBar = v; else if (k === 'label') label = v; else if (k === 'a') a = v;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'label=' + show(label) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
