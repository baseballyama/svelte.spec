<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<section class="a">t</section><p class="b">t</p>{/key}<div class="a">t</div><i class="probe"></i>

<style>
	.a + p + div {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
