<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a b">t</p><p class="c b" id="x">t</p><i class="probe"></i>

<style>
	.a + div.c {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
