<script>
	let on = $state(true);
	let off = $state(false);
</script>

t<section class="a">t</section>{#key on}<b class="a">t</b><b>t</b>{/key}<div><p class="a">t</p><span>t</span></div><i class="probe"></i>

<style>
	b + div {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
