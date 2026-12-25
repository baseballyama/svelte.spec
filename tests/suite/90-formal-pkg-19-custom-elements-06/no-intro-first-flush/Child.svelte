<svelte:options customElement={{ tag: 'ce-f-p1906-no-intro-first-flush', shadow: 'none' }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	let { ...rest } = $props();
	let v0 = $state.raw([]);
	let v1 = $state.raw([1]);
	let v2 = $state.raw([1]);
	function play(node) {
		console.log('intro ' + node.dataset.m);
		return { duration: 100 };
	}
	export function set(name, value) {
		if (name === 'v0') v0 = value;
		if (name === 'v1') v1 = value;
		if (name === 'v2') v2 = value;
	}
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

{#if v0.length}<b data-m="e2" in:play|global></b>{/if}{#key v1[0]}<b data-m="e4-{v1[0]}" in:play></b>{#if v2.length}<b data-m="e6-{v1[0]}" in:play|global></b><b data-m="e7-{v1[0]}" in:play></b>{/if}{/key}
