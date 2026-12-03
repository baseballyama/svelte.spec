<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [] as _}{#each [1] as _}<em class="b"><em>t</em><em class="c">t</em></em>{#each [] as _}<em class="a b">t</em>{/each}{/each}<svelte:element this={'p'} class="c">t</svelte:element>{/each}<i class="probe"></i>

<style>
	#y + em, .c ~ *#y {
		border-top-style: dotted;
	}
	span + section + p.b {
		border-right-style: dotted;
	}
	b.b {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
