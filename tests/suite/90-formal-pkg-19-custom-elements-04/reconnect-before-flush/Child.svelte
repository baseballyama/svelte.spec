<svelte:options customElement={{ tag: 'ce-f-p1904-reconnect-before-flush', props: { kept: { reflect: true, type: "Number" } } }} />

<script module>
	let created = 0;
	const show = (v) => typeof v + ':' + String(v);
	const keys = [];
</script>

<script>
	let { kept = 1, ...rest } = $props();
	const id = ++created;
	export function assign(name, value) {
		if (name === 'kept') kept = value;
	}
</script>

<i>{id}</i><p>{'kept=' + show(kept)}</p><q>{keys.filter((k) => k in rest).map((k) => k + '=' + show(rest[k])).join('|')}</q>
