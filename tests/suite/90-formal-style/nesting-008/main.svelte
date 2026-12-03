<script>
	let on = $state(true);
	let off = $state(false);
</script>

<b class="c a">t</b><i class="probe"></i>

<style>
	span > #y {
		border-top-style: dotted;
		& + #x {
			border-right-style: dotted;
		}
		&.a {
			border-bottom-style: dotted;
		}
	}
	.b {
		border-left-style: dotted;
		&.c {
			float: left;
		}
	}
	span {
		clear: both;
		&.a {
			text-decoration-line: underline;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
