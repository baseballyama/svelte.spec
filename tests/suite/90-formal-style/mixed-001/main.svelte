<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}{#if off}{#if on}<svelte:element this={'section'} class="a">t</svelte:element><span>t</span>{/if}{:else}<span><svelte:element this={'b'} class="a b">t</svelte:element><em>t</em><span class="c">t</span></span><em><em>t</em></em>{/if}<span class="c a" id="x">t</span>{/key}<p class="a" id="y"><span class="a" id="y">{#each [1] as _}<b>t</b>{/each}{#if off}<svelte:element this={'em'}>t</svelte:element><span class="a">t</span>{/if}</span></p><i class="probe"></i>

<style>
	div > em + span.c {
		border-top-style: dotted;
	}
	p.b ~ div + #y, div p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
