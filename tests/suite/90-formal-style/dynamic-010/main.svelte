<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span><em class={off ? 'a' : 'c'}>t</em></span>{#if on}<section>t</section>{/if}<em class="b" class:c={off}>t</em><i class="probe"></i>

<style>
	em + span {
		border-top-style: dotted;
	}
	.b {
		border-right-style: dotted;
	}
	* #x {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
