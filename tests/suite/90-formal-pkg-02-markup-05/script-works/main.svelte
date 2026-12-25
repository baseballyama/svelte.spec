<script>
	let s = $state(0);
	// svelte-ignore state_referenced_locally
	let a = s;
	/* svelte-ignore state_referenced_locally */ let b = [s, () => s, s];
	/* svelte-ignore state_referenced_locally */
	// c
	/* d */
	
	let c = { x: { y: s } };
	let d = Math.max(/* svelte-ignore state_referenced_locally */ s, 1);
	let e = [
		/* svelte-ignore state_referenced_locally */ s
	];
	let f = { x: /* svelte-ignore state_referenced_locally */ s };
	let g = /* svelte-ignore state_referenced_locally */ s;
	let
		/* svelte-ignore state_referenced_locally */
		h = s;
	function k() {
		// svelte-ignore perf_avoid_inline_class
		return new (class {})();
	}
	if (a) {
		// svelte-ignore state_referenced_locally
		let z = s;
		z;
	}
	k;
</script>

{a}{b}{c}{d}{e}{f}{g}{h}
