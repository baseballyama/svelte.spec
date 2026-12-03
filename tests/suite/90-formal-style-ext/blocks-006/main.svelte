<script>
	let on = $state(true);
	let off = $state(false);
</script>

{#key on}<section class="a"><section>tt</section><span class="a">t</span><span class="b">t</span></section>{/key}<p>t</p><p class="b">t</p>{#each [1,2] as _}<b>t</b>{/each}<i class="probe"></i>

<style>
	p + p + b {
		border-top-style: dotted;
	}
	section + span + span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
