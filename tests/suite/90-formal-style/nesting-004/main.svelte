<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p>{#each [1] as _}<em class="a">t</em><b class="c b">t</b>{/each}<span class="b"><b>t</b></span></p><span class="c" id="y">t</span><p class="a"><span><span class="b">t</span></span></p><i class="probe"></i>

<style>
	#x {
		border-top-style: dotted;
		&#y {
			border-right-style: dotted;
		}
		&.c {
			border-bottom-style: dotted;
		}
	}
	b.c > b {
		border-left-style: dotted;
		& + div {
			float: left;
		}
		&#x {
			clear: both;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
