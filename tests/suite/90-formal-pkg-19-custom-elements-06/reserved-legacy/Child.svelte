<svelte:options customElement={{ tag: 'ce-f-p1906-reserved-legacy', props: { cfg: {} } }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	export let a;
	export function probe(el) {
		return [see($$props), see($$restProps)];
	}
</script>

{show(a)}<slot /><slot name="n" />
