<svelte:options customElement={{ tag: 'ce-f-p1903-host-017', props: { a: { reflect: true, type: "String" }, fooBar: { reflect: true, type: "Object" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["a","data-x","foobar","çava"];
</script>

<script>
	export let fooBar = true;
	export let ÇaVa = 3;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'fooBar') fooBar = value;
		if (name === 'ÇaVa') ÇaVa = value;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'ÇaVa=' + show(ÇaVa)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
