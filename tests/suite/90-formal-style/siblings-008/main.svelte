<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a"><b><em class="c b">t</em><span class="b a">t</span><span class="b">t</span></b></p><span class="b c">{#if off}<b id="x">t</b><span>t</span>{/if}{#key on}<em class="b">t</em><span>t</span>{/key}</span>{#each [1,2] as _}<section><b>t</b></section>{#if on}<b class="b c">t</b><b>t</b>{:else}<div class="c">t</div><div id="y">t</div>{/if}{:else}<p><em class="c">t</em><em>t</em><em class="b">t</em></p>{/each}<i class="probe"></i>

<style>
	.c + .a {
		border-top-style: dotted;
	}
	#y + span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
