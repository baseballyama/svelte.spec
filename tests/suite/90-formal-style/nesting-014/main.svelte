<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}<section class="c b">t</section><div class="a b" id="x"><section class="b a">t</section><em class="b a">t</em><b class="a">t</b></div>{/each}<div>t</div><b id="x">{#each [1,2] as _}<span class="c">t</span><em>t</em>{/each}<em>t</em><span class="a"><b class="b" id="y">t</b></span></b><i class="probe"></i>

<style>
	section#x, .c {
		border-top-style: dotted;
		&.c {
			border-right-style: dotted;
		}
		& > span {
			border-bottom-style: dotted;
		}
	}
	section.b {
		border-left-style: dotted;
		& + * {
			float: left;
		}
		&.c {
			clear: both;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
