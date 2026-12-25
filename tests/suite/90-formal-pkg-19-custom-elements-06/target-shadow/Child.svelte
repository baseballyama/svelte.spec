<svelte:options customElement={{ tag: 'ce-f-p1906-target-shadow' }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	let { a = "f", ...rest } = $props();
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

x {show(a)}<slot>none</slot><slot name="n">other</slot>
