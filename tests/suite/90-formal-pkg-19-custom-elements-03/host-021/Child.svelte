<svelte:options customElement={{ tag: 'ce-f-p1903-host-021', props: { ÇaVa: { type: "Array" }, extra: { type: "Boolean" }, list: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","äb","çava"];
</script>

<script>
	let { ÇaVa = $bindable(3), extra, list = $bindable(), Äb = $bindable(), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'ÇaVa') ÇaVa = value;
		if (name === 'extra') extra = value;
		if (name === 'list') list = value;
		if (name === 'Äb') Äb = value;
	}
</script>

<i>{id}</i><p>{'ÇaVa=' + show(ÇaVa) + '|' + 'extra=' + show(extra) + '|' + 'list=' + show(list) + '|' + 'Äb=' + show(Äb)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
