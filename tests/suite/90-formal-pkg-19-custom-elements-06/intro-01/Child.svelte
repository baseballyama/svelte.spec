<svelte:options customElement={{ tag: 'ce-f-p1906-intro-01', shadow: 'none' }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	let { ...rest } = $props();
	let v0 = $state.raw([2]);
	let v1 = $state.raw([2]);
	let v2 = $state.raw([]);
	let v3 = $state.raw([2]);
	let v4 = $state.raw([]);
	let v5 = $state.raw([]);
	function play(node) {
		console.log('intro ' + node.dataset.m);
		return { duration: 100 };
	}
	export function set(name, value) {
		if (name === 'v0') v0 = value;
		if (name === 'v1') v1 = value;
		if (name === 'v2') v2 = value;
		if (name === 'v3') v3 = value;
		if (name === 'v4') v4 = value;
		if (name === 'v5') v5 = value;
	}
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

{#key v0[0]}{#key v1[0]}<b data-m="e3-{v0[0]}-{v1[0]}" in:play><b data-m="e4-{v0[0]}-{v1[0]}" in:play|global></b></b>{/key}{#if v2.length}<b data-m="e6-{v0[0]}" in:play|global><b data-m="e7-{v0[0]}" in:play|global></b><b data-m="e8-{v0[0]}" in:play|global></b></b>{/if}{/key}{#key v3[0]}<b data-m="e10-{v3[0]}" in:play><b data-m="e11-{v3[0]}" in:play|global></b></b>{#if v4.length}<b data-m="e13-{v3[0]}" in:play></b>{/if}{/key}{#if v5.length}<b data-m="e15" in:play><b data-m="e16" in:play|global></b><b data-m="e17" in:play|global></b></b>{/if}
