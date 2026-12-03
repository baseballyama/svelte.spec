<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<p class="b" class:b={on}>t</p><div>t</div>{/key}<i class="probe"></i>

<style>
	span {
		border-top-style: dotted;
	}
	*.a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
