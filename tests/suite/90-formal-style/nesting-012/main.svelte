<script>
	let on = $state(true);
	let off = $state(false);
</script>

<em class="b">t</em>{#if on}<em class="b">t</em>{:else}{#key on}<span class="a c">t</span><b>t</b>{/key}<em class="b a"><span class="c">t</span><em>t</em></em>{/if}<i class="probe"></i>

<style>
	section.c > section.b {
		border-top-style: dotted;
		& + em {
			border-right-style: dotted;
		}
		& {
			border-bottom-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
