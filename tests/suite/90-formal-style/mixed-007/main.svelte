<script>
	let on = $state(true);
	let off = $state(false);
</script>

<div class="c"><div class="b a">t</div><b>t</b><svelte:element this={'section'} class="c b"><em class="b"><em>t</em><svelte:element this={'em'}>t</svelte:element><em class="a c">t</em></em></svelte:element></div>{#if on}<svelte:element this={'div'}>t</svelte:element>{/if}<em class="a c">{#key on}<svelte:element this={'em'} class="b">t</svelte:element>{/key}</em><i class="probe"></i>

<style>
	.c .b ~ #x, section#y #x + em.b {
		border-top-style: dotted;
	}
	section.c .b {
		border-right-style: dotted;
	}
	span, #x ~ span.b {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
