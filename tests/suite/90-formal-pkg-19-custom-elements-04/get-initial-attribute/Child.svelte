<svelte:options customElement={{ tag: 'ce-f-p1904-get-initial-attribute', props: { n: { attribute: "data-n", type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { n = 3, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'n') n = value;
	}
</script>

<i>{id}</i><p>{'n=' + show(n)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
