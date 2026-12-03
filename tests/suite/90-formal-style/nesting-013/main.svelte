<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a">{#each [1] as _}<b>t</b><span>t</span>{/each}<b class="b a"><span>t</span><em class="a b">t</em></b><b class="b">t</b></p><div class="b"><div>t</div>{#each [] as _}<b class="c">t</b><span class="b c" id="x">t</span>{:else}<div class="c">t</div>{/each}</div><div class="b"><em class="b a"><em>t</em></em><span><span class="b a">t</span><b class="c">t</b></span><section><section>t</section></section></div><i class="probe"></i>

<style>
	#x > #y {
		border-top-style: dotted;
		&.c {
			border-right-style: dotted;
		}
	}
	#x {
		border-bottom-style: dotted;
		& + * {
			border-left-style: dotted;
		}
		& + #x {
			float: left;
		}
	}
	span#y > #x, b.a {
		clear: both;
		&.b {
			text-decoration-line: underline;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
