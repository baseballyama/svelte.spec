<svelte:options customElement={{ tag: 'ce-f-p1904-host-010', props: { fooBar: { attribute: "data-foobar", reflect: true, type: "String" }, list: { attribute: "data-list", type: "Object" }, n: { attribute: "data-n", type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-foobar","data-n","fooBar","list"];
</script>

<script>
	let { n = true, extra = true, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') n = value;
		if (name === 'extra') extra = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(n) + '|' + 'extra=' + show(extra)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
