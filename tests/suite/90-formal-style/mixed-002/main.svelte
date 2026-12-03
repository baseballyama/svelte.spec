<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span class="a c"><em class="c">{#if on}<svelte:element this={'span'}>t</svelte:element><em class="a">t</em>{:else}<span class="a">t</span><span class="b">t</span>{/if}<em class="a" id="x">t</em></em></span><em class="c b">{#each [1,2] as _}<b class="a"><svelte:element this={'em'} class="b">t</svelte:element></b>{#if on}<em class="b c">t</em>{/if}{:else}<b><span class="c">t</span><svelte:element this={'b'} class="b c">t</svelte:element><svelte:element this={'span'}>t</svelte:element></b>{/each}</em><i class="probe"></i>

<style>
	.b > .b, .b + #x {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
