<svelte:options customElement={{ tag: 'ce-f-p1906-children-falsy', props: { children: {} } }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	let { children, ...rest } = $props();
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

<slot />{@render children?.()}{show(children)}
