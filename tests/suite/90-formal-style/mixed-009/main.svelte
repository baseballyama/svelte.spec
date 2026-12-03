<script>
	let on = $state(true);
	let off = $state(false);
</script>

<svelte:element this={'p'} class="c b"><em class="b a"><svelte:element this={'em'}>t</svelte:element><span><svelte:element this={'span'}>t</svelte:element><svelte:element this={'em'} id="y">t</svelte:element></span><span id="x">t</span></em></svelte:element><div id="x">t</div><i class="probe"></i>

<style>
	.c {
		border-top-style: dotted;
	}
	.a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
