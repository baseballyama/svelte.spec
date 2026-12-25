<svelte:options customElement={{ tag: 'ce-f-p1906-reserved-identifier', shadow: 'none', props: { cfg: {} } }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	let props = $props();
	export function probe(el) {
		return [$host() === el, see(props)];
	}
</script>

<slot /><slot name="n" />
