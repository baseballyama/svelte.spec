<svelte:options customElement={{ tag: 'ce-f-p1903-host-016', props: { ÇaVa: {}, fooBar: { reflect: true, type: "Boolean" }, extra: { reflect: true, type: "Boolean" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["fooBar","foobar","çava"];
</script>

<script>
	export let ÇaVa;
	export let extra;
	export let flag = false;
	const id = ++created;
	export function assign(name, value) {
		if (name === 'ÇaVa') ÇaVa = value;
		if (name === 'extra') extra = value;
		if (name === 'flag') flag = value;
	}
</script>

<i>{id}</i><p>{'ÇaVa=' + show(ÇaVa) + '|' + 'extra=' + show(extra) + '|' + 'flag=' + show(flag)}</p><q>{keys.filter((k) => k in $$restProps).map((k) => k + '=' + show($$restProps[k])).join('|')}</q>
