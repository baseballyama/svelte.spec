<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span class="a" id="x">t</span><em class="a">t</em><i class="probe"></i>

<style>
	.c + #x {
		border-top-style: dotted;
		& + .b {
			border-right-style: dotted;
		}
		& + #x {
			border-bottom-style: dotted;
		}
	}
	section.a + #y {
		border-left-style: dotted;
		& {
			float: left;
		}
		em {
			clear: both;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
