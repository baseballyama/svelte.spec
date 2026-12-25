<svelte:options customElement={{ tag: 'ce-f-p1904-host-004', props: { extra: { attribute: "data-extra" }, list: { reflect: true } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-extra"];
</script>

<script>
	let { extra = $bindable(false), list = false, n = 7, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'extra') extra = value;
		if (name === 'list') list = value;
		if (name === 'n') n = value;
	}
</script>

<i>{id}</i><p>{'extra=' + show(extra) + '|' + 'list=' + show(list) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
