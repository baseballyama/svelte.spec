<svelte:options customElement={{ tag: 'ce-f-p1903-host-006', props: { Äb: { reflect: true, type: "String" }, ÇaVa: { attribute: "data-çava" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { Äb, ÇaVa, n = 3, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'Äb') Äb = value;
		if (name === 'ÇaVa') ÇaVa = value;
		if (name === 'n') n = value;
	}
</script>

<i>{id}</i><p>{'Äb=' + show(Äb) + '|' + 'ÇaVa=' + show(ÇaVa) + '|' + 'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
