<script>
	let on = $state(true);
	let off = $state(false);
</script>

<div class="b">t{#if on}<span>t</span>{:else}<x-el><div class="a" slot="x">t</div><section class="a">t</section>t<p class="b">t</p></x-el>{/if}</div>{#each [] as _}<i class="b">t</i><section>{#if off}<div class="a">t</div>t{/if}t<span>t</span></section>{/each}<div>t</div><i class="probe"></i>

<style>
	span ~ div ~ div {
		border-top-style: dotted;
	}
	.b + div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
