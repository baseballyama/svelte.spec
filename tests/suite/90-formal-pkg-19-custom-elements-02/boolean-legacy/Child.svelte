<svelte:options customElement={{ tag: 'ce-f-p1902-legacy', props: { a: {}, b: {}, c: {}, d: {}, e: {}, f: {} } }} />

<script module>
	let f = true;
</script>

<script>
	export let a = false;
	export let b = 0;
	export let c;
	let d = true;
	$: e = false;
</script>

<p>{[a, b, c].map((v) => typeof v + ':' + v).join()}</p><q>{['d','e','f'].map((k) => typeof $$restProps[k] + ':' + $$restProps[k]).join()}</q>
