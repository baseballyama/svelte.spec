<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section class="b">{#each [] as _}<b>t</b>{:else}{#if on}t<section>t</section>{:else}<section>t</section>t{/if}{/each}<div class="a">t</div><span>t</span></section>{#each [1,2] as _}<div>t</div>{:else}<b>t</b>{/each}<Child><section class="a">t</section></Child><i class="probe"></i>

<style>
	div ~ section {
		border-top-style: dotted;
	}
	section + div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
