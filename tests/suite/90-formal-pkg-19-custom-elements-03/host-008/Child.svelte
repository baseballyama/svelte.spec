<svelte:options customElement={{ tag: 'ce-f-p1903-host-008', props: { fooBar: { type: "Array" }, n: { attribute: "data-n", type: "Array" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["data-n"];
</script>

<script>
	let { fooBar, n = 3, flag = 3, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'fooBar') fooBar = value;
		if (name === 'n') n = value;
		if (name === 'flag') flag = value;
	}
</script>

<i>{id}</i><p>{'fooBar=' + show(fooBar) + '|' + 'n=' + show(n) + '|' + 'flag=' + show(flag)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
