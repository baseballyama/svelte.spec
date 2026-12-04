<script>
	let on = $state(true);
	let off = $state(false);
</script>

<div class="c"><i class="c">t</i><section class="c">t</section>t</div>{#each [1,2] as _}<section>t</section>{:else}<i>t</i>{/each}<div class="a"><i>t</i></div><i class="probe"></i>

<style>
	i > :root {
		border-top-style: dotted;
	}
	div + :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
