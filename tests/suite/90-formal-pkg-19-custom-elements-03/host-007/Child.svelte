<svelte:options customElement={{ tag: 'ce-f-p1903-host-007', props: { fooBar: { attribute: "data-foobar", reflect: true, type: "Number" }, ÇaVa: { type: "Object" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","ÇaVa"];
</script>

<script>
	let { fooBar = "x", a = "x", ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'fooBar') fooBar = value;
		if (name === 'a') a = value;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'a=' + show(a)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
