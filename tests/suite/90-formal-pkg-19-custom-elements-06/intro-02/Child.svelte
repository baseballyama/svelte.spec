<svelte:options customElement={{ tag: 'ce-f-p1906-intro-02' }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	let { ...rest } = $props();
	let v0 = $state.raw([1,2]);
	let v1 = $state.raw([]);
	let v2 = $state.raw([1]);
	let v3 = $state.raw([]);
	let v4 = $state.raw([1]);
	let v5 = $state.raw([]);
	let v6 = $state.raw([]);
	let v7 = $state.raw([3]);
	let v8 = $state.raw([1]);
	let v9 = $state.raw([1]);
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
		if (name === 'v8') v8 = value;
		if (name === 'v9') v9 = value;
	}
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

{#each v0 as k1 (k1)}<b data-m="e2-{k1}" in:play|global>{#each v1 as k3 (k3)}<b data-m="e4-{k1}-{k3}" in:play></b>{/each}{#if v2.length}<b data-m="e6-{k1}" in:play|global></b>{/if}</b>{#each v3 as k7 (k7)}<b data-m="e8-{k1}-{k7}" in:play><b data-m="e9-{k1}-{k7}" in:play|global></b><b data-m="e10-{k1}-{k7}" in:play|global></b></b>{#if v4.length}<b data-m="e12-{k1}-{k7}" in:play|global></b>{/if}{/each}{/each}{#each v5 as k13 (k13)}{#if v6.length}<b data-m="e15-{k13}" in:play|global></b>{/if}<b data-m="e16-{k13}" in:play><b data-m="e17-{k13}" in:play></b></b>{/each}{#key v7[0]}{#each v8 as k19 (k19)}<b data-m="e20-{v7[0]}-{k19}" in:play></b><b data-m="e21-{v7[0]}-{k19}" in:play></b>{/each}{#key v9[0]}<b data-m="e23-{v7[0]}-{v9[0]}" in:play></b><b data-m="e24-{v7[0]}-{v9[0]}" in:play|global></b>{/key}{/key}
