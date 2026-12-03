<script>
	let on = $state(true);
	let off = $state(false);
</script>

<b id="x">t</b><i class="probe"></i>

<style>
	b.c:is(span, b) {
		border-top-style: dotted;
	}
	.a:has(p, em) {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
