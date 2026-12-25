<svelte:options customElement={{ tag: 'ce-f-p1903-host-020', props: { fooBar: { reflect: true, type: "Object" }, Äb: { attribute: "data-äb", type: "Object" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","data-äb","Äb","çava"];
</script>

<script>
	let { fooBar, ÇaVa = true, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'fooBar') fooBar = value;
		if (name === 'ÇaVa') ÇaVa = value;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'ÇaVa=' + show(ÇaVa)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
