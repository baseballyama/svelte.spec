<script>
	let on = $state(true);
	let off = $state(false);
</script>

<section class="c">{#if on}<p><em>t</em><svelte:element this={'b'}>t</svelte:element><svelte:element this={'span'} class="b">t</svelte:element></p>{/if}</section><svelte:element this={'b'} class="c a" id="y"><span class="a">t</span></svelte:element><i class="probe"></i>

<style>
	em.c > .c + b.b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
