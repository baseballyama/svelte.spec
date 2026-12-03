<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<span><b class="b a">t</b></span><div><p>t</p><span id="x">t</span></div>{/if}<i class="probe"></i>

<style>
	b p:where(section.c) {
		border-top-style: dotted;
	}
	div:not(.c, .c .c) {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
