<svelte:options customElement={{ tag: 'ce-f-p1906-children-legacy', shadow: 'none' }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	export let children;
	export let a = "f";
	export function probe(el) {
		return [see($$props), see($$restProps)];
	}
</script>

<slot>f</slot>{show(children)}
