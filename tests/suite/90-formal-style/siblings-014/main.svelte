<script>
	let on = $state(true);
	let off = $state(false);
</script>

<section class="b">{#key on}<div>t</div><p class="a">t</p>{/key}<section><section>t</section><p class="a">t</p><div class="c">t</div></section></section><i class="probe"></i>

<style>
	p#y + span.b, em + #y {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
