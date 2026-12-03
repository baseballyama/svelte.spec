<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}<span class="b c"><b>t</b><span>t</span></span>{:else}{#if on}<span>t</span>{:else}<em>t</em>{/if}<b class="a"><em>t</em><span>t</span><b class="c" id="y">t</b></b>{/if}{#if off}<em><b>t</b><span class="a">t</span><em class="b c">t</em></em>{:else}<span class="c"><em class="b" id="x">t</em><b class="b a">t</b></span>{#each [] as _}<div>t</div><b>t</b>{/each}{/if}<i class="probe"></i>

<style>
	.a + .c {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
