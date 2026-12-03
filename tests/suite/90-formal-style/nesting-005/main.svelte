<script>
	let on = $state(true);
	let off = $state(false);
</script>

<section class="c b"><em class="b a"><span class="c a">t</span></em></section><i class="probe"></i>

<style>
	*#y {
		border-top-style: dotted;
		& > em {
			border-right-style: dotted;
		}
	}
	em > *#y {
		border-bottom-style: dotted;
		& #y {
			border-left-style: dotted;
		}
		& + em.b {
			float: left;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
