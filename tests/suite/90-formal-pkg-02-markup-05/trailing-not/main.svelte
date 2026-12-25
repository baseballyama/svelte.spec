<script>
	let s = $state(0);
	let a = 1;
	/* svelte-ignore state_referenced_locally */ let b = s;
	let c = 1,
		/* svelte-ignore state_referenced_locally */ d = s;
	let e = Math.max(1,
		/* svelte-ignore state_referenced_locally */ s);
	let f = 1; /* c */ /* svelte-ignore state_referenced_locally */ let g = s;
	let h = 1 + /* svelte-ignore state_referenced_locally */ s;
</script>

{a}{b}{c}{d}{e}{f}{g}{h}
