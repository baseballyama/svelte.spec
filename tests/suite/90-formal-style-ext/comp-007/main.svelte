<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span class="a">t</span><section>t<b class="b">t</b>{#each [] as _}{#if off}<span>t</span>t{:else}<b>t</b>{/if}{#if on}t<p>t</p>{:else}<div class="a">t</div>t{/if}{/each}</section><Child>{#if on}<section>t</section>{:else}t{#key on}t{/key}{/if}<section class="a"><b>t</b></section></Child><i class="probe"></i>

<style>
	.a + section + section {
		border-top-style: dotted;
	}
	span ~ .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
