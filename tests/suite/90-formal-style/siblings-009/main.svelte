<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<div class="a"><div>t</div><span class="a">t</span></div>{/if}<i class="probe"></i>

<style>
	p + p#y, b {
		border-top-style: dotted;
	}
	em ~ em.b {
		border-right-style: dotted;
	}
	.a, .c ~ .a {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
