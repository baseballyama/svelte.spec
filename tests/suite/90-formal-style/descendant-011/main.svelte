<script>
	let on = $state(true);
	let off = $state(false);
</script>

<em class="a b"><span><span class="b"><svelte:element this={'span'} class="b">t</svelte:element><svelte:element this={'b'} class="c b">t</svelte:element><b id="y">t</b></span>{#if on}<svelte:element this={'b'} class="b">t</svelte:element>{:else}<svelte:element this={'span'} class="a">t</svelte:element><b class="b c">t</b>{/if}<span>t</span></span></em><em id="x">t</em><i class="probe"></i>

<style>
	em#x {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
