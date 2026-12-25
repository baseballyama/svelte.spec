<svelte:options customElement={{ tag: 'ce-f-p1903-host-022', props: { fooBar: { reflect: true, type: "Number" }, n: { attribute: "data-n", reflect: true, type: "Object" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","äb"];
</script>

<script>
	let { fooBar = $bindable(true), n = $bindable(), Äb = "x", ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'fooBar') fooBar = value;
		if (name === 'n') n = value;
		if (name === 'Äb') Äb = value;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'n=' + show(n) + '|' + 'Äb=' + show(Äb)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
