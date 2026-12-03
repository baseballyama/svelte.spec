<script>
	let on = $state(true);
	let off = $state(false);
</script>

<b class="b"><span>t</span><b class="a">t</b><b><b class="b">t</b><b>t</b><span class="b c">t</span></b></b><i class="probe"></i>

<style>
	#x {
		border-top-style: dotted;
		& {
			border-right-style: dotted;
		}
		& > #x {
			border-bottom-style: dotted;
		}
	}
	#x {
		border-left-style: dotted;
		& + span.b {
			float: left;
		}
		& {
			clear: both;
		}
	}
	.b {
		text-decoration-line: underline;
		b {
			vertical-align: top;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
