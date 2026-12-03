<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}{#if on}<em>t</em><p>t</p>{/if}{/each}<div>t</div><i class="probe"></i>

<style>
	.a .c:has(span, .a) {
		border-top-style: dotted;
	}
	div.b em.a:where(.b > .a), #y > b.a:has(.c) {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
