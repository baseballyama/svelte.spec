<script>
	const name = 'u';
</script>

<p class="z" class:ab={true} class:x={false}><b class:c={true}>x</b></p>
<svelte:element this={name} class:f={true}>x</svelte:element>

<style>
	.a { color: red }
	.abc { color: red }
	.AB { color: red }
	p.c { color: red }
	b.ab { color: red }
	.ab.c { color: red }
	p.c > b { color: red }
	.f b { color: red }
	.g { color: red }
	p:is(.c, .ab) { color: red }
	p:has(.x) { color: red }
	p { &.c { color: red } }
	.g { b { color: red } }
	p:is(.c, p) > b:where(:is(.ab, b)) { color: red }
	p:has(> .ab) { color: red }
	p:is(:has(.ab)) { color: red }
	p:has(:is(.x, .ab)) { color: red }
	p { b { .ab { color: red } } }
</style>
