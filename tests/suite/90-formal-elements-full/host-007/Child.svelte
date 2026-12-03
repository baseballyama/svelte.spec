<svelte:options customElement={{ props: { a: { type: "Number" } } }} />

<script module>
	let count = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["a","data-x"];
</script>

<script>
	let { n = false, ...rest } = $props();
	const id = ++count;
	export function assign(k, v) {
		if (k === 'n') n = v;
	}
</script>

<i>{id}</i><p>{'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join(',')}</q>
