<script>
	let on = $state(true);
	let off = $state(false);
</script>

<em class="c">{#each [1,2] as _}<em class="c"><b>t</b></em>{:else}<b class="a"><b class="c">t</b><em class="b">t</em></b>{/each}<span class="a">t</span></em><div>{#each [1] as _}<em class="c">t</em><em><span>t</span><b class="b">t</b><em>t</em></em>{/each}{#if off}{#each [1] as _}<span class="a">t</span>{/each}{:else}<p class="b a" id="x"><b class="a">t</b></p><p class="c a">t</p>{/if}</div>{#each [] as _}<b><span class="c" id="y"><span class="a b">t</span><span>t</span></span><b><em>t</em><b>t</b><em>t</em></b><b class="a" id="x"><b class="c b">t</b><span>t</span></b></b><span class="a">t</span>{/each}<i class="probe"></i>

<style>
	*.c {
		border-top-style: dotted;
	}
	section .b {
		border-right-style: dotted;
	}
	#y > #y {
		border-bottom-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
