<script>
	let on = $state(true);
	let off = $state(false);
</script>

<svelte:element this={'p'} class="c" id="x">t</svelte:element><p>t</p><section class="a">t</section><i class="probe"></i>

<style>
	.b {
		border-top-style: dotted;
	}
	#x ~ span.b {
		border-right-style: dotted;
	}
	em ~ p ~ .b {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
