<svelte:options customElement={{ tag: 'ce-f-p1903-host-005', props: { flag: { type: "String" }, n: { type: "Array" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","flag"];
</script>

<script>
	export let n = false;
	export let Äb;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') n = value;
		if (name === 'Äb') Äb = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(n) + '|' + 'Äb=' + show(Äb)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
