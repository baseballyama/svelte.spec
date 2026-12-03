<script>
	let on = $state(true);
	let off = $state(false);
</script>

<b class="b">t</b><em id="y"><b class="a"><em>t</em><b class="a">t</b><span class="b">t</span></b>{#if on}<span class="a">t</span>{/if}{#key on}<em class="a">t</em><span class="a b">t</span>{/key}</em>{#if on}<b><b class="b">t</b><b class="b">t</b><em class="b a">t</em></b>{/if}<i class="probe"></i>

<style>
	#y {
		border-top-style: dotted;
		& {
			border-right-style: dotted;
		}
		&.a {
			border-bottom-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
