<svelte:options customElement={{ tag: 'ce-f-p1906-reserved-rest', props: { cfg: {}, late: {} } }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	let { a, ...rest } = $props();
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

{show(a)}{show(rest["id"])}<slot /><slot name="n" />{@render rest["children"]?.()}
