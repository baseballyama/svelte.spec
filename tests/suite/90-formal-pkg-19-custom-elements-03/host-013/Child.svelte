<svelte:options customElement={{ tag: 'ce-f-p1903-host-013', props: { Äb: { type: "Boolean" }, fooBar: { type: "Array" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-x","foobar"];
</script>

<script>
	export let Äb;
	export let fooBar = false;
	export let list = true;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'Äb') Äb = value;
		if (name === 'fooBar') fooBar = value;
		if (name === 'list') list = value;
	}
</script>

<i>{id}</i><p>{'Äb=' + show(Äb) + '|' + 'fooBar=' + show(fooBar) + '|' + 'list=' + show(list)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
