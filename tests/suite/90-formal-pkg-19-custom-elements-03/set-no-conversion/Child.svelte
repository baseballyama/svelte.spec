<svelte:options customElement={{ tag: 'ce-f-p1903-set-no-conversion', props: { a: { type: "Number" }, b: { type: "Array" }, c: {} } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = ["b"];
</script>

<script>
	let { a, c = "f", ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'a') a = value;
		if (name === 'c') c = value;
	}
</script>

<i>{id}</i><p>{'a=' + show(a) + '|' + 'c=' + show(c)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
