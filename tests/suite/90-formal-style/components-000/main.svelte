<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<p class="b">{#if on}<em class="c">t</em><em class="a">t</em>{:else}<span class="b a">t</span>{/if}</p><div id="y"><span class="a b"><em class="a">t</em><em>t</em><span id="y">t</span></span><section class="b" id="y"><p class="a">t</p><section class="b c">t</section></section>{#each [] as _}<p class="b">t</p>{:else}<span>t</span>{/each}</div>{/key}{#each [] as _}<span class="a">t</span><em class="b a">{#key on}<em>t</em>{/key}</em>{/each}<em class="b"><em class="c b">t</em></em><i class="probe"></i>

<style>
	em {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
