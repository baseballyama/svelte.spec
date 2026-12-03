<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#if on}{#key on}<span>t</span>{/key}{#each [1,2] as _}<span class="b">t</span>{/each}{:else}{#if off}tt{/if}{#each [1,2] as _}tt{:else}t{/each}{/if}{#each [1] as _}<div>t</div>t{/each}{#key on}<div class="b">t<span class="b">t</span><b>t</b></div><section>t</section>{/key}</Child><span class="b">t</span><section class="a">t</section><i class="probe"></i>

<style>
	.a + section ~ section {
		border-top-style: dotted;
	}
	span + span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
