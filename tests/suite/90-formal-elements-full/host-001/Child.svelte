<svelte:options customElement={{ props: { flag: { type: "Boolean" }, label: {  }, a: { attribute: "data-a", type: "String" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","flag"];
</script>

<script>
	let { label = false, a, ...rest } = $props();
	const id = ++count;
	export function assign(k, v) {
		if (k === 'label') label = v; else if (k === 'a') a = v;
	}
</script>

<i>{id}</i><p>{'label=' + show(label) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
