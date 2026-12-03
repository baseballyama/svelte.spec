<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><i class="a">t</i></Child><Child><div class="b">t</div>{#if on}{#if off}<section>t</section><p>t</p>{:else}<div class="a">t</div>{/if}{#each [1,2] as _}{@html "<em></em>"}<div class="b">t</div>{:else}{@html "<em></em>"}{/each}{/if}<i>t</i></Child>{@html "<em></em>"}<i class="probe"></i>

<style>
	div span + i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
