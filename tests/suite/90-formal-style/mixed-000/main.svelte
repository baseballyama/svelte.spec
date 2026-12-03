<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a c">{#if off}<svelte:element this={'em'}>t</svelte:element>{/if}<span class="a">t</span><span class="a"><span><svelte:element this={'em'} class="b">t</svelte:element></span>{#if on}<b class="b">t</b>{:else}<svelte:element this={'b'} class="a">t</svelte:element>{/if}</span></p><section class="a">{#each [1,2] as _}<span class="c">t</span>{/each}{#each [] as _}<b class="b a"><b class="a">t</b></b><div><div>t</div></div>{:else}{#each [1] as _}<span>t</span><svelte:element this={'b'} class="a">t</svelte:element>{/each}{/each}</section><div class="c"><b class="b"><b><svelte:element this={'span'} id="x">t</svelte:element><svelte:element this={'span'}>t</svelte:element></b><em class="a c">t</em><b class="a" id="x"><em class="c" id="x">t</em></b></b><div>t</div><div><em class="a">t</em></div></div><i class="probe"></i>

<style>
	.b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
