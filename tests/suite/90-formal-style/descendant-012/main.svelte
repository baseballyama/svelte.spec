<script>
	let on = $state(true);
	let off = $state(false);
</script>

<svelte:element this={'em'}>{#each [1,2] as _}<svelte:element this={'em'} class="a"><span>t</span><svelte:element this={'span'} class="a c">t</svelte:element></svelte:element>{#key on}<svelte:element this={'em'}>t</svelte:element>{/key}{/each}{#each [1,2] as _}<em><em class="a">t</em><span id="y">t</span></em>{:else}<span>t</span>{/each}</svelte:element><div class="c a"><p class="a">{#if on}<svelte:element this={'em'} class="c">t</svelte:element>{/if}</p>{#each [] as _}<b class="a"><em class="a">t</em><span>t</span></b>{:else}{#key on}<p class="c a">t</p><section class="a c">t</section>{/key}{/each}<em><span class="c">t</span>{#if on}<b class="c">t</b>{:else}<b class="a c">t</b><svelte:element this={'span'}>t</svelte:element>{/if}{#each [1,2] as _}<svelte:element this={'em'}>t</svelte:element><svelte:element this={'span'} class="a">t</svelte:element>{:else}<b class="c">t</b>{/each}</em></div><i class="probe"></i>

<style>
	.b .b section {
		border-top-style: dotted;
	}
	#y section > #x {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
