<svelte:options customElement={{ tag: 'ce-f-p1904-reconnect-values', props: { kept: { reflect: true, type: "Number" }, lost: { type: "Number" }, other: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["id","other"];
</script>

<script>
	let { kept, lost, fallen = "f", ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'kept') kept = value;
		if (name === 'lost') lost = value;
		if (name === 'fallen') fallen = value;
	}
</script>

<i>{id}</i><p>{'kept=' + show(kept) + '|' + 'lost=' + show(lost) + '|' + 'fallen=' + show(fallen)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
