<script>
	let on = $state(true);
	let off = $state(false);
</script>

<b><b><em class="c"><svelte:element this={'span'} class="a">t</svelte:element></em></b>{#each [1,2] as _}<b class="b c"><em class="c">t</em><em>t</em><span class="c" id="x">t</span></b><em class="a"><svelte:element this={'em'} class="a">t</svelte:element><b>t</b></em>{:else}{#each [1,2] as _}<svelte:element this={'span'} class="a">t</svelte:element>{/each}{/each}<span class="c">t</span></b>{#each [1,2] as _}<em class="a" id="x">t</em><section>{#key on}<svelte:element this={'div'} id="x">t</svelte:element><section>t</section>{/key}<svelte:element this={'p'} id="y">t</svelte:element><svelte:element this={'p'}><svelte:element this={'b'} class="b">t</svelte:element></svelte:element></section>{/each}{#each [1,2] as _}<section class="b"><em>t</em><div><div class="c">t</div><em>t</em></div><p><svelte:element this={'em'}>t</svelte:element><svelte:element this={'b'}>t</svelte:element></p></section>{#if off}<section><section>t</section><svelte:element this={'section'} class="a b">t</svelte:element></section>{#key on}<span>t</span>{/key}{/if}{/each}<i class="probe"></i>

<style>
	.c ~ em {
		border-top-style: dotted;
	}
	div ~ #x ~ #x {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
