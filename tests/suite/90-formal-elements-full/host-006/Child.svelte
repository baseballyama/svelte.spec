<svelte:options customElement={{ props: { a: { attribute: "data-a", type: "String" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["a","data-x"];
</script>

<script>
	let { fooBar = true, ...rest } = $props();
	const id = ++count;
	export function assign(k, v) {
		if (k === 'fooBar') fooBar = v;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
