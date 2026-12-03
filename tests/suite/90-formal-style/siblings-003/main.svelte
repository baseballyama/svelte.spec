<script>
	let on = $state(true);
	let off = $state(false);
</script>

<div>{#key on}<section>t</section>{/key}<section>t</section></div>{#key on}<b class="b"><em>t</em><span>t</span><b>t</b></b>{/key}<i class="probe"></i>

<style>
	em + #x {
		border-top-style: dotted;
	}
	.a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
