<svelte:options customElement={{ tag: 'ce-f-p1906-intro-00', shadow: 'none' }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	let { ...rest } = $props();
	let v0 = $state.raw([]);
	let v1 = $state.raw([1,2]);
	let v2 = $state.raw([]);
	let v3 = $state.raw([2]);
	let v4 = $state.raw([3]);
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
	}
	export function probe(el) {
		return [$host() === el, see(rest)];
	}
</script>

<b data-m="e1" in:play>{#if v0.length}{#each v1 as k3 (k3)}<b data-m="e4-{k3}" in:play></b>{/each}<b data-m="e5" in:play|global><b data-m="e6" in:play|global></b></b>{/if}</b>{#each v2 as k7 (k7)}{#key v3[0]}<b data-m="e9-{k7}-{v3[0]}" in:play></b><b data-m="e10-{k7}-{v3[0]}" in:play|global></b>{/key}{/each}<b data-m="e11" in:play>{#key v4[0]}<b data-m="e13-{v4[0]}" in:play|global></b><b data-m="e14-{v4[0]}" in:play|global></b>{/key}</b>
