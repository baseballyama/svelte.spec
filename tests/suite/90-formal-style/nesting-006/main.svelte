<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span class="c a">{#if on}<span>t</span>{/if}</span>{#each [] as _}{#key on}<section>t</section>{/key}{/each}<i class="probe"></i>

<style>
	.a > #x, b {
		border-top-style: dotted;
		.a {
			border-right-style: dotted;
		}
		section.a {
			border-bottom-style: dotted;
		}
	}
	*.b {
		border-left-style: dotted;
		& + b {
			float: left;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
