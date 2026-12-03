<script>
	let on = $state(true);
	let off = $state(false);
</script>

<div class="a">t</div><span class="b">t</span><section class="b"><x-el>{#each [1] as _}<div>t</div><i>t</i>{/each}{#each [] as _}<span class="a">t</span><p slot="y">t</p>{/each}</x-el><x-el><p slot="x">t</p><p class="b">t</p><div class="b">t</div></x-el><div class="a">{#if on}<span>t</span><i class="a">t</i>{/if}t<div class="a"><section class="b">t</section>t</div></div></section><i class="probe"></i>

<style>
	x-el + div {
		border-top-style: dotted;
	}
	div + span + section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
