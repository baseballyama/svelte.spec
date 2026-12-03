<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}{#each [1,2] as _}<b><b class="b a">t</b><svelte:element this={'b'} class="a">t</svelte:element><svelte:element this={'b'} class="b">t</svelte:element></b>{/each}{#if off}<p><span class="c a" id="y">t</span><svelte:element this={'em'} id="x">t</svelte:element></p><span><svelte:element this={'b'} class="c">t</svelte:element></span>{/if}{:else}<div class="a">{#each [1] as _}<p class="a">t</p><svelte:element this={'span'} class="c">t</svelte:element>{/each}</div>{/each}<span class="a"><b class="a"><b id="y"><em id="y">t</em><em>t</em><svelte:element this={'em'} id="x">t</svelte:element></b></b><b id="x">t</b>{#key on}<em class="c"><svelte:element this={'span'} class="a b">t</svelte:element><svelte:element this={'span'}>t</svelte:element><svelte:element this={'span'} class="b">t</svelte:element></em><em class="c">t</em>{/key}</span><i class="probe"></i>

<style>
	section {
		border-top-style: dotted;
	}
	.c {
		border-right-style: dotted;
	}
	.b > *#x p.a {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
