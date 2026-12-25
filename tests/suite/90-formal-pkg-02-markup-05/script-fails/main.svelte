<script>
	let s = $state(0);
	let a = s;
	// svelte-ignore state_referenced_locally
	let b = 1;
	let c = s;
	let d = /* svelte-ignore state_referenced_locally */ s + s;
	/* svelte-ignore perf_avoid_inline_class */
	let e = s;
</script>

{a}{b}{c}{d}{e}
