<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}{#key on}<em class="a">t</em><em><svelte:element this={'em'} class="c b">t</svelte:element><b class="a">t</b></em>{/key}{#each [] as _}<b><span class="a">t</span><span>t</span></b>{:else}<em class="a"><svelte:element this={'em'}>t</svelte:element></em>{/each}{/if}<section><p class="c"><b>t</b><em class="c">t</em><em><svelte:element this={'span'}>t</svelte:element></em></p>{#each [1,2] as _}{#each [1] as _}<section>t</section><b class="c">t</b>{:else}<b>t</b>{/each}{/each}{#key on}<div><div>t</div><svelte:element this={'section'}>t</svelte:element></div>{/key}</section><b><b><span><svelte:element this={'span'} id="y">t</svelte:element><svelte:element this={'span'}>t</svelte:element><span>t</span></span><span><em class="a">t</em></span><span class="b c"><svelte:element this={'b'} class="b">t</svelte:element><svelte:element this={'span'} class="b a">t</svelte:element><span class="b">t</span></span></b></b><i class="probe"></i>

<style>
	#y {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
