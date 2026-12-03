<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<p>t</p>{/key}<span>t</span><section class="b"><section>t</section></section><b class="a">t</b><i class="probe"></i>

<style>
	span + .b + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
