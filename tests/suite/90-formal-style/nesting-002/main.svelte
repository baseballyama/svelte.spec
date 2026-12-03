<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span>{#each [1] as _}<b class="a c">t</b>{:else}<em>t</em>{/each}</span><span><em class="b a" id="y"><em class="b">t</em><b>t</b></em></span><em id="y"><span id="y"><em class="a c">t</em><span class="c">t</span></span><b class="b c">t</b></em><i class="probe"></i>

<style>
	#y #x, span {
		border-top-style: dotted;
		.b {
			border-right-style: dotted;
		}
		& + .a {
			border-bottom-style: dotted;
		}
	}
	.b #y {
		border-left-style: dotted;
		div.a {
			float: left;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
