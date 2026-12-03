<script>
	let on = $state(true);
	let off = $state(false);
</script>

<div><section><p>t</p></section><span class="a">t</span></div>{#each [] as _}{#each [1] as _}<span>t</span>{:else}<div class="c">t</div>{/each}{/each}{#key on}<em><b class="c">t</b><em>t</em><span class="a">t</span></em>{/key}<i class="probe"></i>

<style>
	* + .b {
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
