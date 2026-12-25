<svelte:options customElement={{ tag: 'ce-f-p1906-intro-03', shadow: 'none' }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	let { ...rest } = $props();
	let v0 = $state.raw([]);
	let v1 = $state.raw([1]);
	let v2 = $state.raw([]);
	let v3 = $state.raw([1]);
	let v4 = $state.raw([]);
	let v5 = $state.raw([1]);
	let v6 = $state.raw([1]);
	let v7 = $state.raw([1,2]);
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
		if (name === 'v6') v6 = value;
		if (name === 'v7') v7 = value;
	}
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

<b data-m="e1" in:play|global>{#if v0.length}{#key v1[0]}<b data-m="e4-{v1[0]}" in:play></b><b data-m="e5-{v1[0]}" in:play|global></b>{/key}{#if v2.length}<b data-m="e7" in:play></b>{/if}{/if}</b>{#key v3[0]}{#each v4 as k9 (k9)}<b data-m="e10-{v3[0]}-{k9}" in:play|global></b><b data-m="e11-{v3[0]}-{k9}" in:play|global></b>{/each}{#if v5.length}<b data-m="e13-{v3[0]}" in:play|global></b><b data-m="e14-{v3[0]}" in:play></b>{/if}{/key}{#if v6.length}{#each v7 as k16 (k16)}<b data-m="e17-{k16}" in:play|global></b><b data-m="e18-{k16}" in:play></b>{/each}{/if}
