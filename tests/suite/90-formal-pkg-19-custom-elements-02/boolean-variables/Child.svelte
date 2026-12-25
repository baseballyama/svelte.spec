<svelte:options customElement={{ tag: 'ce-f-p1902-variables', props: { a: {}, b: {}, c: {}, d: {}, e: {}, f: {}, g: {}, h: {}, i: {}, j: {}, k: {} } }} />

<script module>
	let e = false;
	let f = false;
	const g = true, h = $state(true);
</script>

<script>
	let { ...rest } = $props();
	let a = true;
	const b = false;
	let c = $state(false);
	let d = $derived(true);
	let f = 1;
	var i = 1;
	var i = false;
	function fn() {
		let j = true;
		return j;
	}
	let { k } = { k: true };
</script>

<p>{[].map((v) => typeof v + ':' + v).join()}</p><q>{['a','b','c','d','e','f','g','h','i','j','k'].map((k) => typeof rest[k] + ':' + rest[k]).join()}</q>
