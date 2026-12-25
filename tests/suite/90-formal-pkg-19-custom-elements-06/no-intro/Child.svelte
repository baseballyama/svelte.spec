<svelte:options customElement={{ tag: 'ce-f-p1906-no-intro' }} />

<script module>
	const reserved = ['$$slots', '$$host', '$$events'];
	const show = (v) => (typeof v === 'function' ? 'function' : typeof v + ':' + String(v));
	const see = (o) => [...Object.keys(o), ...reserved.filter((k) => k in o || o[k] !== undefined)].sort().join();
</script>

<script>
	let { ...rest } = $props();
	let v0 = $state.raw([1]);
	let v1 = $state.raw([]);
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

<b data-m="e1" in:play></b><b data-m="e2" in:play|global>{#if v0.length}<b data-m="e4" in:play></b><b data-m="e5" in:play|global></b>{/if}</b>{#if v1.length}<b data-m="e7" in:play><b data-m="e8" in:play|global></b></b>{#if v0.length}<b data-m="e10" in:play></b><b data-m="e11" in:play|global></b>{/if}{/if}{#each v2 as k12 (k12)}<b data-m="e13-{k12}" in:play|global></b><b data-m="e14-{k12}" in:play></b>{/each}
