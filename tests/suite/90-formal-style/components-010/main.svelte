<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div>t</div>{#each [] as _}{#each [] as _}<section class="b"><p id="y">t</p></section>{/each}{#key on}<Child><p>t</p></Child>{/key}{/each}<section><div class="a b" id="y">{#if on}<em>t</em><p class="b c">t</p>{:else}<section>t</section><span class="b">t</span>{/if}</div><section id="x">t</section></section><i class="probe"></i>

<style>
	span.a p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
