<script>
	const on = 'x';
	const name = 'u';
</script>

<p class="z" class:a={false} class:b={true} class:on><b class:c-d={false}><i>x</i></b></p>
<q class:e={false} class="y">x</q>
<svelte:element this={name} class:f={false}>x</svelte:element>

<style>
	.a { color: red }
	p.a { color: red }
	.b { color: red }
	.on { color: red }
	.a.b.z:hover { color: red }
	[class].a { color: red }
	.e { color: red }
	.e.y { color: red }
	.f { color: red }
	a.f { color: red }
	p.a > b { color: red }
	.a i { color: red }
	.a > .c-d > i { color: red }
	p.a + q { color: red }
	.b ~ q.e { color: red }
	p:is(.a, .b) { color: red }
	p:where(.a > .c-d, .a) { color: red }
	p:has(> .c-d) { color: red }
	p { &.a > b, .c-d i { color: red } }
	.a { & > b, .c-d { color: red } }
	p:is(.a) > b:where(:is(.c-d)) > i { color: red }
	p:is(:has(.c-d)) { color: red }
	p:has(> :where(b, .c-d) > i) { color: red }
	.a { .c-d { i { color: red } } }
	p { &:has(.c-d) + .e { color: red } }
</style>
