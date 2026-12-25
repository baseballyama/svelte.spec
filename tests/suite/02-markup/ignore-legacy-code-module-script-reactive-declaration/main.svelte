<script module>
	let a = 1;

	export function update() {
		a += 1;
	}
</script>

<script>
	let b;

	// svelte-ignore module-script-reactive-declaration
	$: b = a;
</script>

<p>{b}</p>
