<svelte:options customElement={{ tag: 'ce-f-p1902-declarations', props: { a: {}, b: {}, c: {}, d: {}, e: {}, f: {}, g: {}, h: {} } }} />

<script module>
	let b = false;
	let c = false;
	export const g = false;
	let h = false;
</script>

<script>
	let { h, ...rest } = $props();
	let a = false;
	a = true;
	function b() {}
	class c {}
	label: var d = true;
	let { e } = false;
	let f = `true`;
</script>

<p>{[h].map((v) => typeof v + ':' + v).join()}</p><q>{['a','b','c','d','e','f','g'].map((k) => typeof rest[k] + ':' + rest[k]).join()}</q>
