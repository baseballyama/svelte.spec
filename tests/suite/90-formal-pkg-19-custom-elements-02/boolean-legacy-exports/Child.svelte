<svelte:options customElement={{ tag: 'ce-f-p1902-legacy-exports', props: { a: {}, b: {}, c: {}, d: {}, e: {} } }} />

<script module>
	export let d = false;
	let e = true;
</script>

<script>
	export var a = true;
	let b = false;
	export { b };
	export let c = 'true';
	$: e = 1;
</script>

<p>{[a, b, c].map((v) => typeof v + ':' + v).join()}</p><q>{['d','e'].map((k) => typeof $$restProps[k] + ':' + $$restProps[k]).join()}</q>
