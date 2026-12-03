<script>
	let on = $state(true);
	let off = $state(false);
</script>

<span class="b">t</span>{#each [1] as _}<div><section>tt</section><div class="b">t</div>{#each [1] as _}tt{/each}</div><b class="a">t</b>{:else}{#each [1] as _}<b class="a">t</b>{/each}{/each}<i class="probe"></i>

<style>
	.b + div {
		border-top-style: dotted;
	}
	section + .b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
