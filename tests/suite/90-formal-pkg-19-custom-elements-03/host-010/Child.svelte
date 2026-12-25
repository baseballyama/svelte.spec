<svelte:options customElement={{ tag: 'ce-f-p1903-host-010', props: { Äb: { type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","äb","çava"];
</script>

<script>
	let { Äb = true, ÇaVa = $bindable(), ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'Äb') Äb = value;
		if (name === 'ÇaVa') ÇaVa = value;
	}
</script>

<i>{id}</i><p>{'Äb=' + show(Äb) + '|' + 'ÇaVa=' + show(ÇaVa)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
